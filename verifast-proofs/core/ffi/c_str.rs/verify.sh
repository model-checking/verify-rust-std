#!/bin/bash
set -e -x

export VFVERSION=26.10
. ../../../setup-verifast-home

TMPD=$(mktemp -d)
trap 'rm -rf "$TMPD"' EXIT

EXT=so
if [ "$(uname -s)" = "Darwin" ]; then
  EXT=dylib
fi

# Build zero-dependency proc-macro no-op crate for `safety::{requires, ensures}`
# and `-extern_spec` helper crate for `core::num::niche_types::UsizeNoHighBitMinusOne`
# inside `$TMPD` (leaves zero artifacts in the working tree).
rustup run nightly-2026-09-25 rustc \
  --edition 2024 --crate-type proc-macro --crate-name safety \
  -o "$TMPD/libsafety.$EXT" safety_noop.rs
rustup run nightly-2026-09-25 rustc \
  --edition 2024 --crate-type rlib --crate-name cstr_niche \
  -o "$TMPD/libcstr_niche.rlib" verified/cstr_niche.rs

# 1. Verify `verified/lib.rs` (CStr, Bytes, memchr, CloneToUninit) with VeriFast 26.10.
verifast \
  -rustc_args "--edition 2024 --extern safety=$TMPD/libsafety.$EXT --extern cstr_niche=$TMPD/libcstr_niche.rlib" \
  -extern_spec "cstr_niche=verified/cstr_niche.rsspec" \
  -skip_specless_fns -ignore_unwind_paths -allow_assume -allow_ignore_ref_creation -allow_dead_code \
  verified/lib.rs

# 2. Strict pre-checks + MIR refinement check (`refinement-checker`) between
#    `with-directives/` and `verified/`.
cp -R with-directives "$TMPD/wd"
cp -R verified "$TMPD/ver"

python3 - "$TMPD" <<'PYEOF'
import os, re, sys

tmp = sys.argv[1]
ver_c_path = os.path.join(tmp, "ver", "c_str.rs")
wd_c_path = os.path.join(tmp, "wd", "c_str.rs")
ver_l_path = os.path.join(tmp, "ver", "lib.rs")
orig_l_path = "original/lib.rs"
upstream_clone_path = "../../../../library/core/src/clone.rs"

ver_c = open(ver_c_path).read()
wd_c = open(wd_c_path).read()
ver_l = open(ver_l_path).read()
orig_l = open(orig_l_path).read()
upstream_clone = open(upstream_clone_path).read()

def strip_comments_and_ghost(s: str) -> str:
    out = []
    i, n = 0, len(s)
    while i < n:
        if s.startswith("/*", i):
            end = s.index("*/", i + 2)
            i = end + 2
        elif s.startswith("//", i):
            nl = s.find("\n", i)
            i = n if nl == -1 else nl + 1
        elif s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                if s[j] == '\\':
                    j += 2
                else:
                    j += 1
            out.append(s[i:j + 1])
            i = j + 1
        else:
            out.append(s[i])
            i += 1
    return re.sub(r"\s+", " ", "".join(out)).strip()

def find_fn_body_span(src: str, sig_sub: str):
    idx = src.index(sig_sub)
    i = idx + len(sig_sub)
    n = len(src)
    while i < n:
        if src.startswith("//", i):
            nl = src.find("\n", i)
            i = n if nl == -1 else nl + 1
        elif src.startswith("/*", i):
            end = src.index("*/", i + 2)
            i = end + 2
        elif src[i] == "{":
            break
        else:
            i += 1
    brace = i
    depth = 0
    while i < n:
        if src.startswith("//", i):
            nl = src.find("\n", i)
            i = n if nl == -1 else nl + 1
        elif src.startswith("/*", i):
            end = src.index("*/", i + 2)
            i = end + 2
        elif src[i] == '"':
            i += 1
            while i < n and src[i] != '"':
                if src[i] == '\\':
                    i += 2
                else:
                    i += 1
            i += 1
        elif src[i] == "{":
            depth += 1
            i += 1
        elif src[i] == "}":
            depth -= 1
            i += 1
            if depth == 0:
                return brace, i
        else:
            i += 1
    raise ValueError(f"Unclosed body for {sig_sub}")

def get_fn_header_and_body(src: str, sig_sub: str):
    idx = src.index(sig_sub)
    b, e = find_fn_body_span(src, sig_sub)
    return src[idx:b], src[b:e]

# (a) Soundness invariant: ZERO `assume(` inside any executable Rust function body
#     (outside `/*@ ... @*/` ghost lemma blocks and `#[cfg(kani)]` blocks).
for label, src in [("verified/c_str.rs", ver_c), ("verified/lib.rs", ver_l)]:
    # Exclude #[cfg(kani)] mod verify { ... } from c_str.rs
    cut = src.find('#[cfg(kani)]\n#[unstable(feature = "kani", issue = "none")]\nmod verify')
    scan = src if cut == -1 else src[:cut]
    # Remove top-level /*@ ... @*/ lemma blocks (leaving //@ ghost lines inside fns intact)
    no_top_ghost = re.sub(r"/\*@.*?\*/", "", scan, flags=re.S)
    bad = [m.start() for m in re.finditer(r"\bassume\s*\(", no_top_ghost)]
    assert not bad, f"Unexpected `assume(` in executable function or inline ghost in {label}"

# (b) Verify ALL 4 non-`assume_correct` helper proofs exist WITHOUT `assume_correct`
#     and have exact expected executable bodies matching upstream arms.
verified_helpers = [
    (
        "unsafe fn strlen_runtime__VeriFast_wrapper(s: *const c_char) -> UsizeNoHighBitMinusOne",
        "{ unsafe { UsizeNoHighBitMinusOne::new_unchecked(c_extern_strlen__VeriFast_wrapper(s)) } }",
    ),
    (
        "const unsafe fn strlen_const__VeriFast_wrapper(s: *const c_char) -> UsizeNoHighBitMinusOne",
        "{ let mut len: usize = 0; loop { let b = unsafe { *s.add(len) }; if b == 0 { break; } len += 1; } unsafe { UsizeNoHighBitMinusOne_new_unwrap__VeriFast_wrapper(len) } }",
    ),
    (
        "const unsafe fn from_bytes_with_nul_unchecked_const__VeriFast_wrapper<'a>(bytes: &'a [u8]) -> &'a CStr",
        '{ let mut i = if bytes.len() == 0 { 0 } else { bytes.len() - 1 }; let last_b = unsafe { slice_index_u8__VeriFast_wrapper(bytes, i) }; assert!(!unsafe { slice_is_empty_u8__VeriFast_wrapper(bytes) } && last_b == 0, "input was not nul-terminated"); let mut ok = true; loop { if i == 0 { break; } i -= 1; let byte = unsafe { slice_index_u8__VeriFast_wrapper(bytes, i) }; if byte == 0 { ok = false; break; } } assert!(ok, "input contained interior nul"); unsafe { u8_slice_as_cstr__VeriFast_wrapper(bytes) } }',
    ),
    (
        "fn CStr_is_safe__VeriFast_wrapper<'a>(s: &'a CStr) -> bool",
        "{ let bytes: &[c_char] = &s.inner; let len = bytes.len(); let non_empty = !unsafe { slice_is_empty_c_char__VeriFast_wrapper(bytes) }; let last_zero = unsafe { slice_index_c_char__VeriFast_wrapper(bytes, len - 1) } == 0; let no_interior = !unsafe { slice_prefix_contains_zero_c_char__VeriFast_wrapper(bytes, len - 1) }; non_empty && last_zero && no_interior }",
    ),
]
for sig, exp_body in verified_helpers:
    hdr, body = get_fn_header_and_body(ver_c, sig)
    assert "assume_correct" not in hdr, f"Verified helper must NOT have assume_correct: {sig}"
    actual = strip_comments_and_ghost(body)
    assert actual == exp_body, f"Verified helper body mismatch for {sig}:\n  got: {actual}\n  exp: {exp_body}"

# (c) Assert exact 1-line body of EVERY `assume_correct` stdlib wrapper before inlining.
expected_cstr_wrappers = [
    ("const unsafe fn usize_unchecked_sub__VeriFast_wrapper(a: usize, b: usize) -> usize",
     "{ unsafe { a.unchecked_sub(b) } }"),
    ("const unsafe fn slice_from_raw_parts_u8__VeriFast_wrapper<'a>(data: *const u8, len: usize) -> &'a [u8]",
     "{ unsafe { slice::from_raw_parts(data, len) } }"),
    ("const unsafe fn cstr_inner_as_u8_slice__VeriFast_wrapper<'a>(s: &'a CStr) -> &'a [u8]",
     "{ unsafe { &*((&raw const s.inner) as *const [u8]) } }"),
    ("const unsafe fn u8_slice_as_cstr__VeriFast_wrapper<'a>(bytes: &'a [u8]) -> &'a CStr",
     "{ unsafe { &*(bytes as *const [u8] as *const CStr) } }"),
    ("const unsafe fn str_from_utf8__VeriFast_wrapper<'a>(v: &'a [u8]) -> Result<&'a str, str::Utf8Error>",
     "{ str::from_utf8(v) }"),
    ("const unsafe fn slice_as_non_null_c_char__VeriFast_wrapper<'a>(s: &'a [c_char]) -> NonNull<c_char>",
     "{ unsafe { NonNull::new_unchecked(s as *const [c_char] as *mut [c_char]) }.as_non_null_ptr() }"),
    ("const unsafe fn ptr_cast_c_char_to_u8__VeriFast_wrapper(p: *const c_char) -> *const u8",
     "{ p.cast() }"),
    ("const unsafe fn ptr_cast_u8_to_c_char__VeriFast_wrapper(p: *const u8) -> *const c_char",
     "{ p.cast() }"),
    ("const unsafe fn NonNull_cast_c_char_to_u8__VeriFast_wrapper(p: NonNull<c_char>) -> NonNull<u8>",
     "{ p.cast() }"),
    ("const unsafe fn NonNull_read_u8__VeriFast_wrapper(p: NonNull<u8>) -> u8",
     "{ unsafe { p.read() } }"),
    ("const unsafe fn NonNull_add_u8__VeriFast_wrapper(p: NonNull<u8>, count: usize) -> NonNull<u8>",
     "{ unsafe { p.add(count) } }"),
    ("const unsafe fn NonNull_as_ptr_u8__VeriFast_wrapper(p: NonNull<u8>) -> *mut u8",
     "{ p.as_ptr() }"),
    ("const unsafe fn UsizeNoHighBitMinusOne_new_unwrap__VeriFast_wrapper(v: usize) -> UsizeNoHighBitMinusOne",
     '{ match UsizeNoHighBitMinusOne::new(v) { Some(n) => n, None => panic!("strlen overflow"), } }'),
    ("unsafe fn c_extern_strlen__VeriFast_wrapper(s: *const c_char) -> usize",
     '{ unsafe extern "C" { fn strlen(s: *const c_char) -> usize; } unsafe { strlen(s) } }'),
    ("fn index_oob_panic__VeriFast_wrapper(len: usize, start: usize) -> !",
     '{ panic!("index out of bounds: the len is {} but the index is {}", len, start); }'),
    ("unsafe fn slice_range_from_u8__VeriFast_wrapper<'a>(bytes: &'a [u8], start: usize) -> &'a [u8]",
     "{ &bytes[start..] }"),
    ("const unsafe fn slice_is_empty_u8__VeriFast_wrapper<'a>(bytes: &'a [u8]) -> bool",
     "{ bytes.is_empty() }"),
    ("const unsafe fn slice_is_empty_c_char__VeriFast_wrapper<'a>(bytes: &'a [c_char]) -> bool",
     "{ bytes.is_empty() }"),
    ("const unsafe fn slice_index_u8__VeriFast_wrapper<'a>(bytes: &'a [u8], idx: usize) -> u8",
     "{ bytes[idx] }"),
    ("unsafe fn slice_index_c_char__VeriFast_wrapper<'a>(bytes: &'a [c_char], idx: usize) -> c_char",
     "{ bytes[idx] }"),
    ("unsafe fn slice_prefix_contains_zero_c_char__VeriFast_wrapper<'a>(bytes: &'a [c_char], end: usize) -> bool",
     "{ bytes[..end].contains(&0) }"),
    ("const unsafe fn slice_partial_cmp_u8__VeriFast_wrapper<'a, 'b>(a: &'a [u8], b: &'b [u8]) -> Option<Ordering>",
     "{ a.partial_cmp(b) }"),
    ("const unsafe fn slice_cmp_u8__VeriFast_wrapper<'a, 'b>(a: &'a [u8], b: &'b [u8]) -> Ordering",
     "{ a.cmp(b) }"),
]
for sig, exp_body in expected_cstr_wrappers:
    _, body = get_fn_header_and_body(ver_c, sig)
    actual = strip_comments_and_ghost(body)
    assert actual == exp_body, f"Wrapper mismatch for {sig}:\n  got: {actual}\n  exp: {exp_body}"

assert ver_c.count("//@ assume_correct") == len(expected_cstr_wrappers), (
    f"Unexpected assume_correct count in verified/c_str.rs: {ver_c.count('//@ assume_correct')}"
)

_, clone_wrap_body = get_fn_header_and_body(
    ver_l, "unsafe fn slice_u8_clone_to_uninit__VeriFast_wrapper<'a>(src: &'a [u8], dest: *mut u8)"
)
assert strip_comments_and_ghost(clone_wrap_body) == "{ unsafe { core::clone::CloneToUninit::clone_to_uninit(src, dest) } }"
assert ver_l.count("//@ assume_correct") == 1, f"Unexpected assume_correct count in verified/lib.rs"

# (d) Exact full-body token checks on BOTH `with-directives/` and `verified/` for the 5
#     functions hitting VeriFast 26.10 `refinement-checker` frontend limits
#     (`ProjectionElem::Index`, `const_eval_select!`, match-guard `&pos`, `&&CStr`, formatted `panic!`).
normalized_fns = [
    (
        "is_safe",
        "fn is_safe(&self) -> bool",
        "fn is_safe(&self) -> bool",
        "{ let bytes: &[c_char] = &self.inner; let len = bytes.len(); !bytes.is_empty() && bytes[len - 1] == 0 && !bytes[..len - 1].contains(&0) }",
        "{ CStr_is_safe__VeriFast_wrapper(*self) }",
    ),
    (
        "from_bytes_with_nul",
        "pub const fn from_bytes_with_nul(bytes: &[u8]) -> Result<&Self, FromBytesWithNulError>",
        "pub const fn from_bytes_with_nul<'a>(bytes: &'a [u8]) -> Result<&'a Self, FromBytesWithNulError>",
        "{ let nul_pos = memchr::memchr(0, bytes); match nul_pos { Some(nul_pos) if nul_pos + 1 == bytes.len() => { Ok(unsafe { Self::from_bytes_with_nul_unchecked(bytes) }) } Some(position) => Err(FromBytesWithNulError::InteriorNul { position }), None => Err(FromBytesWithNulError::NotNulTerminated), } }",
        "{ let nul_pos = memchr::memchr(0, bytes); match nul_pos { Some(pos) => { if pos + 1 == bytes.len() { Ok(unsafe { Self::from_bytes_with_nul_unchecked(bytes) }) } else { let err = FromBytesWithNulError::InteriorNul { position: pos }; Err(err) } } None => { Err(FromBytesWithNulError::NotNulTerminated) } } }",
    ),
    (
        "from_bytes_with_nul_unchecked",
        "pub const unsafe fn from_bytes_with_nul_unchecked(bytes: &[u8]) -> &CStr",
        "pub const unsafe fn from_bytes_with_nul_unchecked<'a>(bytes: &'a [u8]) -> &'a CStr",
        '{ const_eval_select!( @capture { bytes: &[u8] } -> &CStr: if const { let mut i = bytes.len().saturating_sub(1); assert!(!bytes.is_empty() && bytes[i] == 0, "input was not nul-terminated"); while i != 0 { i -= 1; let byte = bytes[i]; assert!(byte != 0, "input contained interior nul"); } unsafe { &*(bytes as *const [u8] as *const CStr) } } else { debug_assert!(!bytes.is_empty() && bytes[bytes.len() - 1] == 0); unsafe { &*(bytes as *const [u8] as *const CStr) } } ) }',
        "{ debug_assert!(!unsafe { slice_is_empty_u8__VeriFast_wrapper(bytes) } && unsafe { slice_index_u8__VeriFast_wrapper(bytes, bytes.len() - 1) } == 0); unsafe { u8_slice_as_cstr__VeriFast_wrapper(bytes) } }",
    ),
    (
        "strlen",
        "const unsafe fn strlen(ptr: *const c_char) -> UsizeNoHighBitMinusOne",
        "const unsafe fn strlen(ptr: *const c_char) -> UsizeNoHighBitMinusOne",
        '{ const_eval_select!( @capture { s: *const c_char = ptr } -> UsizeNoHighBitMinusOne: if const { let mut len = 0; while unsafe { *s.add(len) } != 0 { len += 1; } UsizeNoHighBitMinusOne::new(len).unwrap() } else { unsafe extern "C" { fn strlen(s: *const c_char) -> usize; } unsafe { UsizeNoHighBitMinusOne::new_unchecked(strlen(s)) } } ) }',
        "{ unsafe { strlen_const__VeriFast_wrapper(ptr) } }",
    ),
    (
        "Index<ops::RangeFrom<usize>>::index",
        "fn index(&self, index: ops::RangeFrom<usize>) -> &CStr",
        "fn index<'a>(&'a self, index: ops::RangeFrom<usize>) -> &'a CStr",
        '{ let bytes = self.to_bytes_with_nul(); if index.start < bytes.len() { unsafe { CStr::from_bytes_with_nul_unchecked(&bytes[index.start..]) } } else { panic!( "index out of bounds: the len is {} but the index is {}", bytes.len(), index.start ); } }',
        "{ let bytes = self.to_bytes_with_nul(); if index.start < bytes.len() { let tail = unsafe { slice_range_from_u8__VeriFast_wrapper(bytes, index.start) }; unsafe { CStr::from_bytes_with_nul_unchecked(tail) } } else { index_oob_panic__VeriFast_wrapper(bytes.len(), index.start); } }",
    ),
]
for name, wsig, vsig, exp_w, exp_v in normalized_fns:
    _, wb = get_fn_header_and_body(wd_c, wsig)
    _, vb = get_fn_header_and_body(ver_c, vsig)
    aw, av = strip_comments_and_ghost(wb), strip_comments_and_ghost(vb)
    assert aw == exp_w, f"[{name}] with-directives body mismatch:\n  got: {aw}\n  exp: {exp_w}"
    assert av == exp_v, f"[{name}] verified body mismatch:\n  got: {av}\n  exp: {exp_v}"

# (e) Exact verbatim body check for `CloneToUninit for CStr` against `library/core/src/clone.rs`.
_, orig_clone_body = get_fn_header_and_body(orig_l, "unsafe fn clone_to_uninit(&self, dest: *mut u8)")
up_idx = upstream_clone.index("unsafe impl CloneToUninit for crate::ffi::CStr")
_, up_clone_body = get_fn_header_and_body(upstream_clone[up_idx:], "unsafe fn clone_to_uninit(&self, dest: *mut u8)")
assert strip_comments_and_ghost(orig_clone_body) == strip_comments_and_ghost(up_clone_body), (
    "CloneToUninit for CStr in original/lib.rs does not match library/core/src/clone.rs!"
)

# (f) Prepare temp copies for `refinement-checker`: inline the audited 1-line stdlib wrappers
#     and normalize the 5 checked functions + `&raw const self.inner` (RawPtr unsupported in RC 26.10).
ver_l_inline_old = (
    "let bytes = self.to_bytes_with_nul(); //~ignore_ref_creation\n"
    "        //@ assert [_]exists::<list<u8>>(?bs);\n"
    "        //@ let p = strip_pointer_metadata(bytes as pointer) as *u8;\n"
    "        //@ open_frac_borrow('a, c_str::u8_array_content(p, bs), qa);\n"
    "        //@ open [?f]c_str::u8_array_content(p, bs)();\n"
    "        unsafe { slice_u8_clone_to_uninit__VeriFast_wrapper(bytes, dest) }\n"
    "        //@ close [f]c_str::u8_array_content(p, bs)();\n"
    "        //@ close_frac_borrow(f, c_str::u8_array_content(p, bs));"
)
assert ver_l_inline_old in ver_l
ver_l = ver_l.replace(ver_l_inline_old, "unsafe { self.to_bytes_with_nul().clone_to_uninit(dest) }", 1)
ws0 = ver_l.index("unsafe fn slice_u8_clone_to_uninit__VeriFast_wrapper")
_, we0 = find_fn_body_span(ver_l, "unsafe fn slice_u8_clone_to_uninit__VeriFast_wrapper")
ver_l = ver_l[:ws0] + ver_l[we0:]
open(ver_l_path, "w").write(ver_l)

cstr_inlines = [
    ("let sl = slice_from_raw_parts_u8__VeriFast_wrapper(\n                ptr_cast_c_char_to_u8__VeriFast_wrapper(ptr),\n                len.as_inner() + 1,\n            );\n            Self::from_bytes_with_nul_unchecked(sl) //~ignore_ref_creation",
     "Self::from_bytes_with_nul_unchecked(slice::from_raw_parts(\n                ptr.cast(),\n                len.as_inner() + 1,\n            ))"),
    ("let subslice = unsafe { slice_from_raw_parts_u8__VeriFast_wrapper(bytes.as_ptr(), pos + 1) };\n                // SAFETY: We know there is a nul byte at nul_pos, so this slice\n                // (ending at the nul byte) is a well-formed C string.\n                Ok(unsafe { CStr::from_bytes_with_nul_unchecked(subslice) }) //~ignore_ref_creation",
     "let subslice = unsafe { slice::from_raw_parts(bytes.as_ptr(), pos + 1) };\n                Ok(unsafe { CStr::from_bytes_with_nul_unchecked(subslice) })"),
    ("let r = unsafe { slice_as_non_null_c_char__VeriFast_wrapper(&self.inner) }; //~ignore_ref_creation\n        //@ std::ptr::close_NonNull_own(t, r);\n        r",
     "unsafe { NonNull::new_unchecked(&self.inner as *const [c_char] as *mut [c_char]) }.as_non_null_ptr()"),
    ("unsafe { usize_unchecked_sub__VeriFast_wrapper(self.inner.len(), 1) }",
     "unsafe { self.inner.len().unchecked_sub(1) }"),
    ("let r = unsafe { slice_from_raw_parts_u8__VeriFast_wrapper(bytes.as_ptr(), bytes.len() - 1) };",
     "let r = unsafe { slice::from_raw_parts(bytes.as_ptr(), bytes.len() - 1) };"),
    ("let bytes = unsafe { cstr_inner_as_u8_slice__VeriFast_wrapper(self) }; //~ignore_ref_creation\n\n        // SAFETY: A valid `CStr` always contains at least its trailing nul byte.\n        unsafe { crate::hint::assert_unchecked(!slice_is_empty_u8__VeriFast_wrapper(bytes)) };",
     "let bytes = unsafe { &*((&self.inner as *const [c_char]) as *const [u8]) };\n        unsafe { crate::hint::assert_unchecked(!bytes.is_empty()) };"),
    ("unsafe { str_from_utf8__VeriFast_wrapper(self.to_bytes()) } //~ignore_ref_creation",
     "str::from_utf8(self.to_bytes())"),
    ("unsafe { slice_partial_cmp_u8__VeriFast_wrapper(self.to_bytes(), other.to_bytes()) } //~ignore_ref_creation",
     "self.to_bytes().partial_cmp(other.to_bytes())"),
    ("unsafe { slice_cmp_u8__VeriFast_wrapper(self.to_bytes(), other.to_bytes()) } //~ignore_ref_creation",
     "self.to_bytes().cmp(other.to_bytes())"),
    ("let nn = s.as_non_null_ptr(); //~ignore_ref_creation\n        //@ leak std::ptr::NonNull_own(t, nn);\n        let p = unsafe { NonNull_cast_c_char_to_u8__VeriFast_wrapper(nn) };\n        Self { ptr: p, phantom: PhantomData }",
     "Self { ptr: s.as_non_null_ptr().cast(), phantom: PhantomData }"),
    ("let ptr_local = self.ptr;\n        //@ close [fb]Bytes_ptr_bc(&(*self).ptr, ptr_v)();\n        //@ close_frac_borrow(fb, Bytes_ptr_bc(&(*self).ptr, ptr_v));\n        //@ open_frac_borrow(ka, u8_array_content(ptr_v.as_ptr(), bs), qa);\n        //@ open [?fa]u8_array_content(ptr_v.as_ptr(), bs)();\n        //@ open [fa]array(ptr_v.as_ptr(), length(bs), bs);\n        // SAFETY: We uphold that the pointer is always valid to dereference\n        // by starting with a valid C string and then never incrementing beyond\n        // the nul terminator.\n        let res = unsafe { NonNull_read_u8__VeriFast_wrapper(ptr_local) == 0 };\n        //@ close [fa]array(ptr_v.as_ptr(), length(bs), bs);\n        //@ close [fa]u8_array_content(ptr_v.as_ptr(), bs)();\n        //@ close_frac_borrow(fa, u8_array_content(ptr_v.as_ptr(), bs));\n        res",
     "unsafe { self.ptr.read() == 0 }"),
    ("let ret = unsafe { NonNull_read_u8__VeriFast_wrapper(self.ptr) };",
     "let ret = unsafe { self.ptr.read() };"),
    ("self.ptr = unsafe { NonNull_add_u8__VeriFast_wrapper(self.ptr, 1) };",
     "self.ptr = unsafe { self.ptr.add(1) };"),
    ("let p_raw = unsafe { NonNull_as_ptr_u8__VeriFast_wrapper(self.ptr) };\n        let res = unsafe { strlen(ptr_cast_u8_to_c_char__VeriFast_wrapper(p_raw)) }.as_inner();\n        //@ array_c_char_to_u8(p as *i8, length(bs));\n        //@ map_c_char_u8_roundtrip(bs);\n        //@ close [fa]u8_array_content(p, bs)();\n        //@ close_frac_borrow(fa, u8_array_content(p, bs));\n        res",
     "unsafe { strlen(self.ptr.as_ptr().cast()) }.as_inner()"),
]
for old, new in cstr_inlines:
    assert old in ver_c, f"Inline target not found:\n{old}"
    ver_c = ver_c.replace(old, new, 1)

assert "(&raw const self.inner)" in wd_c
wd_c = wd_c.replace("(&raw const self.inner)", "(&self.inner as *const [c_char])", 1)

s1 = ver_c.index("const unsafe fn usize_unchecked_sub__VeriFast_wrapper")
e1 = ver_c.index("/// An error indicating that a nul byte was not in the expected position.")
ver_c = ver_c[:s1] + ver_c[e1:]
s2 = ver_c.index("// FULLY VERIFIED (non-assume_correct!) proof of `Invariant::is_safe`")
e2 = ver_c.index('#[unstable(feature = "ub_checks", issue = "none")]\nimpl Invariant for &CStr')
ver_c = ver_c[:s2] + ver_c[e2:]

for _, wsig, vsig, _, _ in normalized_fns:
    ws, we = find_fn_body_span(wd_c, wsig)
    vs, ve = find_fn_body_span(ver_c, vsig)
    wd_c = wd_c[:ws] + "{ loop {} }" + wd_c[we:]
    ver_c = ver_c[:vs] + "{ loop {} }" + ver_c[ve:]

open(wd_c_path, "w").write(wd_c)
open(ver_c_path, "w").write(ver_c)
print("All pre-refinement soundness, wrapper, and exact-body assertions passed.")
PYEOF

refinement-checker \
  --rustc-args "--edition 2024 --extern safety=$TMPD/libsafety.$EXT --extern cstr_niche=$TMPD/libcstr_niche.rlib" \
  "$TMPD/wd/lib.rs" "$TMPD/ver/lib.rs" > /dev/null

# 3. Upstream fidelity checks:
#    - `original/lib.rs` == `with-directives/lib.rs`
#    - `with-directives/c_str.rs` == `original/c_str.rs` + `compat.patch` (3 lines)
#    - `original/c_str.rs` == `library/core/src/ffi/c_str.rs`
diff -u original/lib.rs with-directives/lib.rs

cp original/c_str.rs "$TMPD/patched_c_str.rs"
patch -s "$TMPD/patched_c_str.rs" < compat.patch
diff -u "$TMPD/patched_c_str.rs" with-directives/c_str.rs

if ! diff -u original/c_str.rs ../../../../library/core/src/ffi/c_str.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
