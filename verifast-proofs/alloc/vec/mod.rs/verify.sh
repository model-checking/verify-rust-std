set -e -x

export VFVERSION=26.10

# Ensure VeriFast toolchain is available; also ensure pinned rustc (nightly-2026-09-25)
# is installed even when $VERIFAST_HOME was restored from a cache.
. ../../../setup-verifast-home
if ! rustup toolchain list | grep -q '^nightly-2026-09-25'; then
  rustup toolchain install nightly-2026-09-25
fi

STAGE="$(mktemp -d)"
trap 'rm -rf "$STAGE"' EXIT

if [[ "$(uname)" == "Darwin" ]]; then
  SO_EXT="dylib"
else
  SO_EXT="so"
fi

rustc +nightly-2026-09-25 --edition 2021 --crate-type proc-macro --crate-name safety \
  -o "$STAGE/libsafety.$SO_EXT" safety_stub.rs

ALLOC_SRC="../../../../library/alloc/src"
VF_ORIG="$VERIFAST_HOME/tests/rust/safe_abstraction/vec/original"

stage_tree() {
  local dst="$1"
  mkdir -p "$dst/boxed" "$dst/collections/vec_deque" "$dst/raw_vec" "$dst/vec"
  cp lib.rs "$dst/lib.rs"
  for f in alloc.rs borrow.rs boxed.rs fmt.rs intrinsics.rs macros.rs panicking.rs slice.rs str.rs string.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$VF_ORIG/$f" > "$dst/$f"
  done
  for f in "$VF_ORIG/boxed/"*.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$f" > "$dst/boxed/$(basename "$f")"
  done
  sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$VF_ORIG/collections/mod.rs" > "$dst/collections/mod.rs"
  for f in "$VF_ORIG/collections/vec_deque/"*.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$f" > "$dst/collections/vec_deque/$(basename "$f")"
  done
  cp "$ALLOC_SRC/raw_vec/mod.rs" "$dst/raw_vec/mod.rs"
  for f in "$ALLOC_SRC/vec/"*.rs; do
    base="$(basename "$f")"
    case "$base" in
      verify*.rs) ;;
      *) cp "$f" "$dst/vec/$base" ;;
    esac
  done
}

stage_tree "$STAGE/original"
cp original/vec_mod.rs "$STAGE/original/vec/mod.rs"
cp original/spec_extend_with.rs "$STAGE/original/vec/spec_extend_with.rs"
cp original/set_len_on_drop.rs "$STAGE/original/vec/set_len_on_drop.rs"

cp -a "$STAGE/original" "$STAGE/with-directives"
cp ../../raw_vec/mod.rs/with-directives/raw_vec.rs "$STAGE/with-directives/raw_vec/mod.rs"
cp with-directives/spec_extend_with.rs "$STAGE/with-directives/vec/spec_extend_with.rs"

cp -a "$STAGE/with-directives" "$STAGE/verified"
cp verified/raw_vec_mod.rs "$STAGE/verified/raw_vec/mod.rs"
cp verified/vec_mod.rs "$STAGE/verified/vec/mod.rs"
cp verified/spec_extend_with.rs "$STAGE/verified/vec/spec_extend_with.rs"
cp verified/set_len_on_drop.rs "$STAGE/verified/vec/set_len_on_drop.rs"

RUSTC_ARGS="--crate-name alloc --edition 2024 --extern safety=$STAGE/libsafety.$SO_EXT"

# Run VeriFast and enforce that verification succeeds with `0 errors found` AND
# at least `min_stmts` statements verified (preventing silent passes on 0 statements).
# Always print VeriFast diagnostics before failing (even under `set -e`).
LAST_VF_STMTS=0
run_vf_checked() {
  local label="$1"
  local min_stmts="$2"
  shift 2
  local log="$STAGE/vf_${label}.log"
  local rc=0
  verifast "$@" > "$log" 2>&1 || rc=$?
  cat "$log"
  if [[ "$rc" -ne 0 ]]; then
    echo "[verify.sh] ERROR: verifast failed for '$label' (exit $rc)" >&2
    return "$rc"
  fi
  LAST_VF_STMTS="$(python3 - "$log" "$label" "$min_stmts" << 'PY'
import re, sys
txt = open(sys.argv[1]).read()
label, min_stmts = sys.argv[2], int(sys.argv[3])
m = re.search(r"0 errors found \((\d+) statements verified\)", txt)
assert m, f"[{label}] Missing '0 errors found (<N> statements verified)' line in VeriFast output"
n = int(m.group(1))
assert n >= min_stmts and n > 0, f"[{label}] Verified statement count {n} < required minimum {min_stmts}"
print(n)
PY
)"
  echo "[verify.sh] $label: 0 errors found ($LAST_VF_STMTS statements verified >= $min_stmts)"
}

run_rc_checked() {
  local label="$1"
  shift
  local log="$STAGE/rc_${label}.log"
  local rc=0
  refinement-checker "$@" > "$log" 2>&1 || rc=$?
  if [[ "$rc" -ne 0 ]]; then
    cat "$log"
    echo "[verify.sh] ERROR: refinement-checker failed for '$label' (exit $rc)" >&2
    return "$rc"
  fi
  echo "[verify.sh] refinement-checker ($label): OK"
}

run_vf_checked "verified" 2000 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/verified/lib.rs"
STMTS_VERIFIED="$LAST_VF_STMTS"

# Verify the `T: TrivialClone` specialization of `SpecExtendWith::spec_extend_with`
# separately (VeriFast 26.10 maps both Rust specializations to the same symbol name,
# so annotating both in one crate triggers "Duplicate function prototype").
cp -a "$STAGE/verified" "$STAGE/verified_trivial"
cp verified/spec_extend_with_trivial.rs "$STAGE/verified_trivial/vec/spec_extend_with.rs"
run_vf_checked "verified_trivial" 2000 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/verified_trivial/lib.rs"
STMTS_TRIVIAL="$LAST_VF_STMTS"

# Non-vacuity client proofs: verify that an ordinary safe-Rust caller starting
# from `Vec::new_in(alloc)` (with only `thread_token(currentThread)` and `<A>.own`)
# establishes the exact precondition of ALL 9 verified unified-crate targets:
# `default SpecExtendWith::spec_extend_with`, `TrivialClone SpecExtendWith::spec_extend_with`,
# `Vec::extend_desugared`, `Vec::retain_mut`, `Vec::dedup_by`, `Vec::dedup_tail`,
# `Vec::truncate`, `Vec::clear`, and `<Vec<T, A> as Drop>::drop`.
cp -a "$STAGE/verified" "$STAGE/client"
cp non_vacuity_client.rs "$STAGE/client/vec/non_vacuity_client.rs"
python3 - "$STAGE/client/vec/mod.rs" "$STAGE/client/vec/spec_extend_with.rs" non_vacuity_client.rs non_vacuity_client_spec_extend_with.rs << 'PY'
import sys
vec_mod, spec_ew, client_rs, client_sew = sys.argv[1:5]
assert "assume(" not in open(client_rs).read(), "non_vacuity_client.rs must contain zero assume() statements"
assert "assume(" not in open(client_sew).read(), "non_vacuity_client_spec_extend_with.rs must contain zero assume() statements"
with open(vec_mod, "a") as f:
    f.write("\nmod non_vacuity_client;\n")
txt = open(spec_ew).read()
marker = "\nimpl<T: TrivialClone, A: Allocator> SpecExtendWith<T> for Vec<T, A> {"
assert marker in txt, "Expected TrivialClone impl in spec_extend_with.rs"
txt = txt[: txt.index(marker)] + "\n" + open(client_sew).read()
open(spec_ew, "w").write(txt)
PY
run_vf_checked "client" "$((STMTS_VERIFIED + 1))" -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/client/lib.rs"

cp -a "$STAGE/verified_trivial" "$STAGE/client_trivial"
python3 - "$STAGE/client_trivial/vec/spec_extend_with.rs" non_vacuity_client_trivial_spec_extend_with.rs << 'PY'
import sys
spec_ew, client_triv = sys.argv[1:3]
assert "assume(" not in open(client_triv).read(), "non_vacuity_client_trivial_spec_extend_with.rs must contain zero assume() statements"
with open(spec_ew, "a") as f:
    f.write("\n" + open(client_triv).read())
PY
run_vf_checked "client_trivial" "$((STMTS_TRIVIAL + 1))" -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/client_trivial/lib.rs"

# Companion zero-`assume` proof of `SetLenOnDrop::{new, increment_len, drop}` (no `-allow_assume`!):
run_vf_checked "set_len_on_drop_proof" 100 -rustc_args "--edition 2024" -ignore_unwind_paths set_len_on_drop_proof.rs
python3 - "$ALLOC_SRC/vec/set_len_on_drop.rs" set_len_on_drop_proof.rs << 'PY'
import re, sys

def strip_comments(code: str) -> str:
    # Remove block comments (including VeriFast /*@ ... @*/) and line comments (including //@)
    code = re.sub(r"/\*.*?\*/", "", code, flags=re.S)
    code = re.sub(r"//[^\n]*", "", code)
    return re.sub(r"\s+", " ", code).strip()

def extract_fn_body(src: str, header_re: str) -> str:
    m = re.search(header_re, src, flags=re.S)
    assert m, f"Could not locate function header matching {header_re!r}"
    # Find opening brace of the function body (skipping ghost blocks /*@ ... @*/ and //@ lines)
    i = m.end()
    n = len(src)
    while i < n:
        if src.startswith("/*", i):
            end = src.find("*/", i + 2)
            assert end != -1
            i = end + 2
        elif src.startswith("//", i):
            end = src.find("\n", i + 2)
            i = n if end == -1 else end + 1
        elif src[i] == "{":
            break
        else:
            i += 1
    assert i < n and src[i] == "{", f"Missing body brace for {header_re!r}"
    depth = 0
    start = i
    while i < n:
        if src.startswith("/*", i):
            end = src.find("*/", i + 2)
            assert end != -1
            i = end + 2
            continue
        if src.startswith("//", i):
            end = src.find("\n", i + 2)
            i = n if end == -1 else end + 1
            continue
        if src[i] == "{":
            depth += 1
        elif src[i] == "}":
            depth -= 1
            if depth == 0:
                return strip_comments(src[start + 1 : i])
        i += 1
    raise AssertionError(f"Unclosed body brace for {header_re!r}")

src = open(sys.argv[1]).read()
prf = open(sys.argv[2]).read()

prod_new = extract_fn_body(src, r"pub\(super\)\s+fn\s+new\s*\([^)]*\)\s*->\s*Self")
prod_inc = extract_fn_body(src, r"pub\(super\)\s+fn\s+increment_len\s*\([^)]*\)")
prod_drop = extract_fn_body(src, r"impl\s+Drop\s+for\s+SetLenOnDrop<'_>\s*\{.*?fn\s+drop\s*\(&mut\s+self\)")

checks = [
    ("new_checked", r"pub\s+unsafe\s+fn\s+new_checked\s*\([^)]*\)\s*->\s*Self", prod_new),
    ("increment_len_checked", r"pub\s+unsafe\s+fn\s+increment_len_checked\s*\([^)]*\)", prod_inc),
    ("increment_len_preserves_bound", r"pub\s+unsafe\s+fn\s+increment_len_preserves_bound\s*\([^)]*\)", prod_inc),
    ("drop_writeback_preserves_fbc", r"pub\s+unsafe\s+fn\s+drop_writeback_preserves_fbc\s*\([^)]*\)", prod_drop),
    ("drop_writeback_exact", r"pub\s+unsafe\s+fn\s+drop_writeback_exact\s*\([^)]*\)", prod_drop),
    ("SetLenOnDropTrait::increment_len", r"impl<'a>\s+SetLenOnDropTrait<'a>\s*\{.*?pub\s+unsafe\s+fn\s+increment_len\s*\([^)]*\)", prod_inc),
    ("SetLenOnDropTrait::drop", r"impl<'a>\s+Drop\s+for\s+SetLenOnDropTrait<'a>\s*\{.*?fn\s+drop\s*\(&mut\s+self\)", f"unsafe {{ {prod_drop} }}"),
]
for name, pat, expected in checks:
    got = extract_fn_body(prf, pat)
    assert got == expected, f"Body mismatch for {name}: got {got!r}, expected {expected!r}"
trait_new = extract_fn_body(prf, r"impl<'a>\s+SetLenOnDropTrait<'a>\s*\{.*?pub\s+unsafe\s+fn\s+new\s*\([^)]*\)\s*->\s*Self")
assert trait_new == "let local_len = *len; let res = SetLenOnDropTrait { local_len, len: len as *mut usize, _marker: PhantomData }; res", f"Unexpected SetLenOnDropTrait::new body: {trait_new!r}"
assert "assume(" not in prf, "set_len_on_drop_proof.rs must contain zero assume() statements"
print(f"set_len_on_drop_proof.rs scoped method-body sync check ({len(checks) + 1}/8 methods, 0 assume): OK")
PY
run_rc_checked "original->with-directives" --ignore-directives --rustc-args "$RUSTC_ARGS" "$STAGE/original/lib.rs" "$STAGE/with-directives/lib.rs"
run_rc_checked "with-directives->verified" --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/verified/lib.rs"
run_rc_checked "with-directives->verified_trivial" --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/verified_trivial/lib.rs"

if ! diff original/vec_mod.rs "$ALLOC_SRC/vec/mod.rs"; then
  echo "::error title=VeriFast proof out of date::original/vec_mod.rs differs from library/alloc/src/vec/mod.rs"
  false
fi
if ! diff original/spec_extend_with.rs "$ALLOC_SRC/vec/spec_extend_with.rs"; then
  echo "::error title=VeriFast proof out of date::original/spec_extend_with.rs differs from library/alloc/src/vec/spec_extend_with.rs"
  false
fi
if ! diff original/set_len_on_drop.rs "$ALLOC_SRC/vec/set_len_on_drop.rs"; then
  echo "::error title=VeriFast proof out of date::original/set_len_on_drop.rs differs from library/alloc/src/vec/set_len_on_drop.rs"
  false
fi
python3 sync_raw_vec.py --check

# Trust-boundary invariant check: lexically extract ALL VeriFast ghost regions
# (`//@ ...` and `/*@ ... @*/`) across every local `.rs` file so whitespace
# `assume( false )`, multiple `assume(...)` on one line, block-form `/*@ ... @*/`
# trust markers, or swapping in an unaudited `assume(...)` / `assume_correct`
# CANNOT slip past silently. Matches `README.md` 1-to-1.
python3 - << 'PY'
import glob, re
from collections import Counter

def extract_ghost_regions(src: str) -> list[str]:
    """Lex Rust source and return all VeriFast ghost regions (`//@ ...` and `/*@ ... @*/`),
    skipping Rust string/raw-string/char literals and regular non-ghost comments."""
    regions = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        # Raw string literal: r"...", r#"..."#, br"...", br#"..."#, cr"...", cr#"..."#
        if c in ("r", "b", "c"):
            j = i + 1 if c == "r" else (i + 2 if i + 1 < n and src[i + 1] == "r" else -1)
            if j != -1:
                k = j
                while k < n and src[k] == "#":
                    k += 1
                if k < n and src[k] == '"':
                    hashes = k - j
                    end_delim = '"' + ("#" * hashes)
                    end = src.find(end_delim, k + 1)
                    i = n if end == -1 else end + len(end_delim)
                    continue
        # Char literal (distinguish lifetimes `'a` from char literals `'x'`, `'\''`, `'\"'`)
        if c == "'" or (c == "b" and i + 1 < n and src[i + 1] == "'"):
            j = i + 1 if c == "'" else i + 2
            if j + 1 < n and src[j] == "\\":
                k = j + 2
                while k < n and src[k] != "'" and src[k] != "\n":
                    k += 1
                if k < n and src[k] == "'":
                    i = k + 1
                    continue
            elif j + 1 < n and src[j + 1] == "'":
                i = j + 2
                continue
        # Normal / byte / C string literal
        if c == '"' or (c in ("b", "c") and i + 1 < n and src[i + 1] == '"'):
            i = i + 1 if c == '"' else i + 2
            while i < n:
                if src[i] == "\\":
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            continue
        # Line comments vs `//@` VeriFast line annotations
        if src.startswith("//", i):
            nl = src.find("\n", i + 2)
            end = n if nl == -1 else nl
            if src.startswith("//@", i):
                regions.append((i, src[i + 3 : end]))
            i = n if nl == -1 else nl + 1
            continue
        # Block comments vs `/*@ ... @*/` VeriFast block annotations
        if src.startswith("/*", i):
            if src.startswith("/*@~", i):
                end = src.find("@*/", i + 4)
                assert end != -1, "Unterminated /*@~ ... @*/ VeriFast directive"
                directive = src[i + 4 : end].strip()
                assert directive == "mut", (
                    f"Forbidden /*@~ ... @*/ VeriFast directive {directive!r} "
                    "(only /*@~mut@*/ is permitted; must contain no assume/assume_correct)"
                )
                i = end + 3
            elif src.startswith("/*@", i):
                # VeriFast ghost blocks end at `@*/` (respecting nested regular comments)
                end = src.find("@*/", i + 3)
                assert end != -1, "Unterminated /*@ ... @*/ VeriFast annotation block"
                regions.append((i, src[i + 3 : end]))
                i = end + 3
            else:
                depth = 1
                i += 2
                while i < n and depth > 0:
                    if src.startswith("/*", i):
                        depth += 1
                        i += 2
                    elif src.startswith("*/", i):
                        depth -= 1
                        i += 2
                    else:
                        i += 1
            continue
        i += 1
    return regions

def strip_ghost_comments(g: str) -> str:
    g = re.sub(r"/\*.*?\*/", " ", g, flags=re.S)
    g = re.sub(r"//[^\n]*", " ", g)
    return g

def parse_assumes(ghost_code: str) -> list[str]:
    out = []
    for m in re.finditer(r"\bassume\s*\(", ghost_code):
        idx = m.end()
        depth = 1
        start = idx
        while idx < len(ghost_code) and depth > 0:
            ch = ghost_code[idx]
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            idx += 1
        assert depth == 0, f"Unbalanced parentheses in ghost assume: {ghost_code[m.start():m.start()+60]!r}"
        inner = re.sub(r"\s+", " ", ghost_code[start : idx - 1]).strip()
        out.append(inner)
    return out

def enclosing_fn_for_pos(src: str, pos: int) -> str:
    # Find the nearest preceding Rust `fn <name>` header (ignoring comments/ghost blocks)
    prefix = src[:pos]
    matches = list(re.finditer(r"(?m)^\s*(?:pub(?:\([^)]*\))?\s+)?(?:default\s+)?(?:const\s+)?(?:unsafe\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\b", prefix))
    assert matches, f"Could not determine owning fn for assume_correct at offset {pos}"
    return matches[-1].group(1)

EXPECTED_AC_FNS = {
    "verified/raw_vec_mod.rs": [
        "reserve",
    ],
    "verified/spec_extend_with.rs": [
        "clone__VeriFast_wrapper",
        "set_len_on_drop_increment_one__VeriFast_wrapper",
    ],
    "verified/spec_extend_with_trivial.rs": [
        "copy_from_nonoverlapping_trivial__VeriFast_wrapper",
        "mem_forget_trivial__VeriFast_wrapper",
    ],
    "verified/vec_mod.rs": [
        "size_hint_lower__VeriFast_wrapper",
        "saturating_add_one_usize__VeriFast_wrapper",
        "call_fn_mut1__VeriFast_wrapper",
        "call_fn_mut2__VeriFast_wrapper",
        "hint_unlikely__VeriFast_wrapper",
        "vec_get_unchecked_mut__VeriFast_wrapper",
        "vec_as_mut_slice__VeriFast_wrapper",
        "ptr_drop_in_place_mut__VeriFast_wrapper",
        "forget_vec_guard__VeriFast_wrapper",
    ],
}

EXPECTED_ASSUMES = {
    "verified/raw_vec_mod.rs": [
        "upcast::<UsizeNoHighBit, UsizeNoHighBit>(v.cap) == v.cap",
        "std::mem::size_of::<T0>() == std::mem::size_of::<T1>() && std::mem::align_of::<T0>() == std::mem::align_of::<T1>()",
        "upcast::<RawVecInner<A0>, RawVecInner<A1>>(v.inner) == RawVecInner::<A1> { ptr: upcast(v.inner.ptr), cap: upcast(v.inner.cap), alloc: upcast(v.inner.alloc) }",
        "upcast::<UsizeNoHighBit, UsizeNoHighBit>(v.inner.cap) == v.inner.cap",
    ],
    "verified/set_len_on_drop.rs": [
        "upcast::<usize, usize>(v.local_len) == v.local_len",
    ],
    "verified/vec_mod.rs": [
        "of_u8s_::<T1>(bs) == some(upcast::<T0, T1>(x))",
        "upcast::<usize, usize>(v.len) == v.len",
        "upcast::<RawVec<T0, A0>, RawVec<T1, A1>>(v.buf) == raw_vec::RawVec::<T1, A1> { inner: upcast(v.buf.inner) }",
        "lifetime_inclusion(k, lft_of_type::<T>()) && lifetime_inclusion(k, lft_of_type::<A>())",
    ],
}

scanned_files = sorted(set(glob.glob("*.rs") + glob.glob("verified/*.rs") + glob.glob("with-directives/*.rs")))
assert len(scanned_files) >= 11, f"Unexpectedly few local .rs files scanned: {scanned_files}"

ac_total = 0
ag_total = 0
for f in scanned_files:
    txt = open(f).read()
    # Guard against raw `assume(false)` with arbitrary whitespace anywhere in the file.
    assert not re.search(r"\bassume\s*\(\s*false\s*\)", txt), f"Forbidden assume(false) found in {f}"
    regions = extract_ghost_regions(txt)
    ac_fns = []
    assumes = []
    for pos, raw_g in regions:
        g = strip_ghost_comments(raw_g)
        for _ in re.finditer(r"\bassume_correct\b", g):
            ac_fns.append(enclosing_fn_for_pos(txt, pos))
        assumes.extend(parse_assumes(g))
    for expr in assumes:
        assert expr.lower() != "false", f"Forbidden ghost assume(false) found in {f}"
    exp_ac_fns = EXPECTED_AC_FNS.get(f, [])
    assert Counter(ac_fns) == Counter(exp_ac_fns), (
        f"{f}: assume_correct inventory mismatch!\n"
        f"  expected: {exp_ac_fns}\n"
        f"  actual:   {ac_fns}"
    )
    exp_assumes = EXPECTED_ASSUMES.get(f, [])
    assert Counter(assumes) == Counter(exp_assumes), (
        f"{f}: ghost assume inventory mismatch!\n"
        f"  expected: {exp_assumes}\n"
        f"  actual:   {assumes}"
    )
    ac_total += len(ac_fns)
    ag_total += len(assumes)

assert ac_total == 14, f"Expected 14 local assume_correct directives, found {ac_total}"
assert ag_total == 9, f"Expected 9 local ghost assume(...) statements, found {ag_total}"
print(f"Trust-boundary inventory check ({len(scanned_files)} files, {ac_total} assume_correct, {ag_total} ghost assume, 0 assume(false)): OK")
PY
