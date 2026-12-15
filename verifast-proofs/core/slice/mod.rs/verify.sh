#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"
cd "$SCRIPT_DIR"

# 1. Verify original/slice/{mod,raw,rotate}.rs are byte-identical to library/core/src/slice/
for f in mod.rs raw.rs rotate.rs; do
  if ! diff -u "original/slice/$f" "$REPO_ROOT/library/core/src/slice/$f"; then
    echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
    exit 1
  fi
done

# 2. Static text audit of the .rs files under verified/: no assume(...), #[verifast::trusted], assume_correct,
#    __VeriFast_wrapper, allow_assume, allow_ignore_ref_creation, and no bodyless lem / lem_auto.
#    Limits of this audit (see TRUSTED-BASE.md, section 1):
#    - It does not scan verified/std_extra.rsspec, where the trusted lemmas, predicates and contracts are.
#    - The bodyless-lemma pattern of this step matches only a declaration whose header, up to the ';', is on one
#      line; step 2b parses every lemma declaration and does not have this limit.
#    - VeriFast does not check a type_proj_def or type_pred_def against rustc; step 2b compares the set of such
#      definitions in verified/**/*.rs with the expected list (two of each, all in verified/lib.rs).
#    - It cannot see what the patched verifier assumes by itself (std::ptr::ref_valid at function entry, patch 03).
#    The same step checks that every const generic parameter declared in these files has type usize: the trusted
#    lemma array_type_layout<T, N> is justified only for a usize N (TRUSTED-BASE.md, section 3.6).
python3 - "$SCRIPT_DIR/verified" <<'PY'
import os, re, sys
root = sys.argv[1]
patterns = [
    ("assume(", re.compile(r"\bassume\s*\(")),
    ("#[verifast::trusted]", re.compile(r"#\[verifast::trusted\]")),
    ("assume_correct", re.compile(r"\bassume_correct\b")),
    ("__VeriFast_wrapper", re.compile(r"__VeriFast_wrapper")),
    ("allow_assume", re.compile(r"allow_assume")),
    ("allow_ignore_ref_creation", re.compile(r"allow_ignore_ref_creation")),
    ("bodyless lem", re.compile(r"^\s*(?://@)?\s*(?:lem|lem_auto)\b[^;{]*;\s*$")),
]
# A const generic parameter, with or without a default: `const N: usize`, `const N: usize = 4`. A `const` item ends
# with `;` and is not matched. The name `usize` must be the primitive type, so an alias of that name is forbidden.
const_param = re.compile(r"\bconst\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([^,>=;(){}]+?)\s*(?:=\s*[^,>;(){}=]*)?[,>]")
usize_alias = re.compile(r"\btype\s+usize\b|\buse\b[^;]*\bas\s+usize\b|\b(?:struct|enum|union|trait|mod)\s+usize\b|\b(?:fn\s+\w+|impl)\s*<(?:[^<>]*,)?\s*usize\s*[,:>]")
assert [m.group(2) for m in const_param.finditer("fn f<const N: usize, const M: isize = 0, const K: u8>() { const C: i32 = 1; }")] == ["usize", "isize", "u8"]
for sample in ("type usize = isize;", "use core::primitive::isize as usize;", "struct usize;", "fn f<usize, const N: usize>()", "impl<T, usize: Copy> X"):
    assert usize_alias.search(sample), sample
assert not usize_alias.search("impl<T, const N: usize> [[T; N]] { fn f<const M: usize>(x: Vec<usize>) -> usize { x.len() as usize } }")
hits = 0
const_params = 0
for dp, _, fns in os.walk(root):
    for fn in sorted(fns):
        if not fn.endswith(".rs"):
            continue
        p = os.path.join(dp, fn)
        for i, line in enumerate(open(p), 1):
            for name, rx in patterns:
                if rx.search(line):
                    print(f"FORBIDDEN [{name}] {p}:{i}: {line.rstrip()}", file=sys.stderr)
                    hits += 1
        for m in usize_alias.finditer(open(p).read()):
            print(f"FORBIDDEN [a declaration named usize] {p}: {m.group(0)}", file=sys.stderr)
            hits += 1
        for m in const_param.finditer(open(p).read()):
            const_params += 1
            if m.group(2) != "usize":
                print(f"FORBIDDEN [const generic parameter that is not usize] {p}: {m.group(0)}", file=sys.stderr)
                hits += 1
if hits != 0:
    sys.exit(1)
if const_params == 0:
    print("Static text audit: found no const generic parameter; the pattern no longer matches the sources", file=sys.stderr)
    sys.exit(1)
print("Static text audit of verified/**/*.rs (.rs files only; std_extra.rsspec is not scanned): 0 forbidden patterns")
print(f"Const generic parameters in verified/**/*.rs: {const_params}, all of type usize")
PY

# 2b. Every lemma in verified/**/*.rs has a body, and the type_pred_def/type_proj_def set is the expected one.
(cd "$SCRIPT_DIR" && python3 - <<'PY'
EXPECTED_LEMMAS = 72
EXPECTED_TYPE_DEFS = [
    'type_proj_def for<T> <usize as std::slice::SliceIndex<[T]>>::Output = T;',
    "type_proj_def for<'a, T> <slice::iter::Iter<'a, T> as std::iter::Iterator>::Item = &'a T;",
    "type_pred_def for<'a, T> <slice::iter::Iter<'a, T>>.slice_iter_view = slice_iter_view_impl::<'a, T>;",
    "type_pred_def for<'a, T> <&'a T>.ref_ptr = ref_ptr_impl::<'a, T>;",
]
# Calls, in verified/**/*.rs, of trusted lemmas that have a side condition VeriFast does not check
# (TRUSTED-BASE.md). A new call fails this step until it is counted here and justified there.
EXPECTED_CALLS = {
    'array_share_ref_init': 4,
    'array_type_layout': 12,
    'array_type_size_bound': 7,
    'begin_local_array_share': 2,
    'begin_local_share_Range_usize': 3,
    'begin_local_share_RangeInclusive_usize': 3,
    'copy_own_dup': 1,
    'immut_local_ref_initialized_Range_usize': 1,
    'immut_local_ref_initialized_RangeInclusive_usize': 1,
    'open_copy_array_share': 1,
}
import glob, re, sys
# Every lemma in the ghost code of verified/**/*.rs must have a body. A lemma without a body is an axiom; axioms
# belong in std_extra.rsspec, where TRUSTED-BASE.md lists them. The declaration is parsed, not pattern-matched:
# name, generics, parameter list, optional result type, then either `;` (no body) or the specification clauses
# followed by `{`.
LEM = re.compile(r"\blem(?:_auto(?:\s*\([^)]*\))?)?\s+([A-Za-z_][A-Za-z0-9_:]*)")
CLAUSE = re.compile(r"(req|ens|decreases|on_unwind_ens)\b")
OPEN, CLOSE = "([{", ")]}"

def ghost_code(src):
    parts = [m.group(1) for m in re.finditer(r"/\*@(.*?)@\*/", src, re.S)]
    parts.append("\n".join(m.group(1) for m in re.finditer(r"(?m)^[ \t]*//@(.*)$", src)))
    text = "\n".join(parts)
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    return re.sub(r"//[^\n]*", " ", text)

def skip_ws(t, i):
    while i < len(t) and t[i].isspace():
        i += 1
    return i

def skip_group(t, i, op, cl):
    depth = 0
    while i < len(t):
        c = t[i]
        if c == op:
            depth += 1
        elif c == cl and not (cl == ">" and t[i - 1] == "-"):
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    return i

def lemmas_without_body(text):
    found, bad = 0, []
    for m in LEM.finditer(text):
        found += 1
        name, i = m.group(1), skip_ws(text, m.end())
        if text[i:i + 1] == "<":
            i = skip_ws(text, skip_group(text, i, "<", ">"))
        if text[i:i + 1] != "(":
            bad.append((name, "no parameter list"))
            continue
        i = skip_ws(text, skip_group(text, i, "(", ")"))
        if text.startswith("->", i):
            i += 2
            while i < len(text) and text[i] not in ";{" and not re.match(r"\s(?:req|ens|nonghost_callers_only)\b", text[i:i + 24]):
                i += 1
            i = skip_ws(text, i)
        if text[i:i + 1] == ";":
            bad.append((name, "no body"))
            continue
        while True:
            if text.startswith("nonghost_callers_only", i):
                i = skip_ws(text, i + len("nonghost_callers_only"))
                continue
            if not CLAUSE.match(text, i):
                break
            depth = 0
            while i < len(text) and not (text[i] == ";" and depth == 0):
                depth += (text[i] in OPEN) - (text[i] in CLOSE)
                i += 1
            i = skip_ws(text, i + 1)
        if text[i:i + 1] != "{":
            bad.append((name, "no body after the specification"))
    return found, bad

# The check must recognize the forms a bodyless lemma can take; otherwise it proves nothing.
for sample in ("lem f<T>(x: *T);\n req true;\n ens true;\n",
               "lem f(x: i32)\n nonghost_callers_only\n req true;\n ens true;\n lem g() req true; ens true; { }",
               "lem_auto f<'a, T>(x: &'a T) -> bool;\n req true;\n ens result;\n",
               "lem f(x: i32)\n req match o { Option::None => true, Option::Some(v) => v == 1 };\n ens true;\n;"):
    assert [r for _, r in lemmas_without_body(sample)[1]], sample
assert lemmas_without_body("lem f<T>(x: *T) -> bool\n req [1/2](*x |-> ?v);\n ens result == (v == v);\n{ return true; }\nlem g()\n nonghost_callers_only\n req true;\n ens true;\n{}") == (2, [])

# A `type_pred_def` or `type_proj_def` is accepted by VeriFast for any type of this crate without a check
# against rustc, so each one is part of what a reviewer must read. The list below is every such definition in
# verified/**/*.rs; a new one fails this step until it is added here and described in TRUSTED-BASE.md.
total, failed, type_defs = 0, False, []
calls = {name: 0 for name in EXPECTED_CALLS}
for path in sorted(glob.glob("verified/**/*.rs", recursive=True)):
    code = ghost_code(open(path).read())
    found, bad = lemmas_without_body(code)
    total += found
    type_defs += [" ".join(d.split()) for d in re.findall(r"(?m)\btype_(?:pred|proj)_def\b.*;[ \t]*$", code)]
    for name in EXPECTED_CALLS:
        calls[name] += len(re.findall(r"\b" + name + r"(?:::<|\()", code))
    for name, why in bad:
        print(f"ERROR: lemma {name} in {path}: {why}", file=sys.stderr)
        failed = True
if failed:
    sys.exit(1)
if sorted(type_defs) != sorted(EXPECTED_TYPE_DEFS):
    for d in sorted(set(type_defs) - set(EXPECTED_TYPE_DEFS)):
        print(f"ERROR: type definition not in the expected list: {d}", file=sys.stderr)
    for d in sorted(set(EXPECTED_TYPE_DEFS) - set(type_defs)):
        print(f"ERROR: expected type definition not found: {d}", file=sys.stderr)
    print(f"ERROR: found {len(type_defs)} type_pred_def/type_proj_def in verified/**/*.rs, expected {len(EXPECTED_TYPE_DEFS)}", file=sys.stderr)
    sys.exit(1)
# The immut_local_ref_initialized_* lemmas are sound only for the address of a local declared without `mut`
# (std_extra.rsspec). VeriFast cannot check that. This check fails closed: every line that contains the lemma name
# must be exactly `//@ std::immut_local_ref_initialized_...(&x);`, and in the function that contains it (comments
# removed) the name `x` must occur first in a single `let x`, and otherwise only as `&x`. Every line of that
# function that contains `x` must also have one of the five forms in IMMUT_USES. That excludes `mut x`, a
# parameter `x`, a second binding, a raw pointer to `x` (also one made from `&x`), a macro that receives `x`, and
# any use the check does not know. No `loop`, `while` or `for` may stand between the start of the function and
# the call.
FN_START = r"(?m)^[ \t]*(?:pub(?:\([^)]*\))?[ \t]+)?(?:const[ \t]+)?(?:unsafe[ \t]+)?fn[ \t]+\w+"
IMMUT_CALL = re.compile(r"[ \t]*//@ std::immut_local_ref_initialized_\w+\(&([A-Za-z_][A-Za-z0-9_]*)\);")
IMMUT_USES = (r"let X = [A-Za-z_][A-Za-z0-9_:]*\(\*[a-z]+\);",
              r"//@ std::immut_local_ref_initialized_[A-Za-z0-9_]+\(&X\);",
              r"//@ std::begin_local_share_[A-Za-z0-9_]+\([a-z]+, [a-z]+, &X\);",
              r"//@ std::end_local_share_[A-Za-z0-9_]+\([a-z]+, [a-z]+, &X\);",
              r"let [a-z]+ = [a-z]+\.is_overlapping\(&X\);")
def immut_local_problems(text):
    problems = []
    starts = [m.start() for m in re.finditer(FN_START, text)]
    offset = 0
    for line in text.split("\n"):
        here, offset = offset, offset + len(line) + 1
        if "immut_local_ref_initialized_" not in line:
            continue
        m = IMMUT_CALL.fullmatch(line)
        before = [i for i in starts if i < here]
        if not m or not before:
            problems.append(f"{line.strip()}: the line must be exactly `//@ std::immut_local_ref_initialized_...(&x);`, inside a function")
            continue
        x = m.group(1)
        after = [i for i in starts if i > here]
        strip = lambda part: re.sub(r"//(?!@)[^\n]*", "", part)
        head, body = strip(text[before[-1]:here]), strip(text[before[-1]:(after[0] if after else len(text))])
        uses = [body[max(0, u.start() - 4):u.start()] for u in re.finditer(r"(?<![A-Za-z0-9_])" + x + r"(?![A-Za-z0-9_])", body)]
        bad = [u for u in uses[1:] if not u.endswith("&")]
        if not uses or uses[0] != "let " or bad or re.search(r"\b(?:loop|while|for)\b", head):
            problems.append(f"{line.strip()}: in its function `{x}` must occur first in one `let {x}` and then only as `&{x}`, "
                            f"with no loop before the call (text before each occurrence: {uses})")
            continue
        word = re.compile(r"(?<![A-Za-z0-9_])" + x + r"(?![A-Za-z0-9_])")
        unknown = [l.strip() for l in body.split("\n") if word.search(l)
                   and not any(re.fullmatch(u.replace("X", x), l.strip()) for u in IMMUT_USES)]
        if unknown:
            problems.append(f"{line.strip()}: a line of its function uses `{x}` in a form that is not in IMMUT_USES: {unknown}")
    return problems
_ok = ("fn f() {\n    let b = Range::from(*other);\n    //@ std::immut_local_ref_initialized_Range_usize(&b);\n"
       "    //@ std::begin_local_share_Range_usize(kr, t, &b);\n    let r = a.is_overlapping(&b);\n"
       "    //@ std::end_local_share_Range_usize(kr, t, &b);\n    r\n}\n")
assert immut_local_problems(_ok) == []
for _old, _new in (("let b", "let mut b"), ("let b", "let mut\n    b"), ("fn f() {", "fn f(mut b: R) {"), ("fn f() {", "fn f(b: R) {"),
                   ("(&b);", "(p);"), ("(&b);", "((&b));"), ("(&b);", " (&b);"), ("(&b);", "(&b); //@ leak true;"),
                   ("std::immut", "let b = 1; //@ std::immut"), ("//@ std", "let y = 1; //@ std"),
                   ("    let r", "    let p = &raw const b;\n    let r"), ("    let r", "    let p = &raw const (b);\n    let r"),
                   ("    r\n", "    let b = 2;\n    r\n"), ("    let r", "    m!(b);\n    let r"), ("is_overlapping(&b)", "is_overlapping(&mut b)"), ("    let r", "    b.start = 7;\n    let r"),
                   ("    let b = Range::from(*other);\n", "    m!(b); // let b = Range::from(*other);\n"), ("    let b = Range::from(*other);\n", "    loop {\n    let b = Range::from(*other);\n"),
                   ("    let b = Range::from(*other);\n", ""),
                   ("    let r", "    let p = core::ptr::from_ref(&b) as *mut Range<usize>;\n    let r"),
                   ("is_overlapping(&b)", "is_overlapping(core::ptr::from_ref(&b))"), ("    r\n", "    h(&b);\n    r\n"),
                   ("Range::from(*other)", "Range::from(*other).f(&b)")):
    assert _old in _ok and len(immut_local_problems(_ok.replace(_old, _new))) == 1, (_old, _new)
assert len(immut_local_problems(_ok + "fn g2() {\n    //@ std::immut_local_ref_initialized_Range_usize(&b);\n}\n")) == 1
assert len(immut_local_problems(_ok.replace("    //@ std", "    /*@ std").replace("(&b);", "(&b); @*/"))) == 1
for path in sorted(glob.glob("verified/**/*.rs", recursive=True)):
    for problem in immut_local_problems(open(path).read()):
        print(f"ERROR: {path}: {problem}", file=sys.stderr)
        failed = True
if failed:
    sys.exit(1)
if calls != EXPECTED_CALLS:
    for name in EXPECTED_CALLS:
        if calls[name] != EXPECTED_CALLS[name]:
            print(f"ERROR: {calls[name]} calls of the trusted lemma {name} in verified/**/*.rs, expected {EXPECTED_CALLS[name]}", file=sys.stderr)
    sys.exit(1)
if total != EXPECTED_LEMMAS:
    print(f"ERROR: found {total} lemmas in verified/**/*.rs, expected {EXPECTED_LEMMAS}; update this number together with the documents", file=sys.stderr)
    sys.exit(1)
print(f"OK: all {total} lemmas in verified/**/*.rs have a body; {len(type_defs)} type_pred_def/type_proj_def, all in the expected list; calls of side-conditioned trusted lemmas as counted: {calls} (std_extra.rsspec is trusted and not covered).")
PY
)

# 2c. Normal form of verified/ and pins. Steps 2 and 2b read the sources as text. This step rejects every text that
#     VeriFast could read differently from them, pins the trusted files by hash, and counts, over the whole text
#     (comments included), the words that TRUSTED-BASE.md gives numbers for. Every rule fails closed.
(cd "$SCRIPT_DIR" && python3 -I - <<'PY'
PINNED_SHA256 = {
    "verified/std_extra.rsspec":
        "e2a69425c3aedf9676b13dd3954560c156858581f56af761e8c7aec298cce6cc",
}
OTHER_FILES = {"verified/std_extra.rsspec"}  # the only file under verified/ that is not a .rs file
WORD_COUNTS = {
    "lem": 72,
    "lem_auto": 0,
    "type_pred_def": 2,
    "type_proj_def": 4,
    "allow_dead_code": 25,
    "leak": 46,
    "array_share_ref_init": 4,
    "array_ref_valid_len": 2,
    "begin_local_array_share": 2,
    "begin_local_share_Range_usize": 3,
    "begin_local_share_RangeInclusive_usize": 3,
    "copy_own_dup": 1,
    "copy_foreach_dup": 6,
    "copy_within_pre": 2,
    "open_copy_array_share": 1,
    "immut_local_ref_initialized_Range_usize": 1,
    "immut_local_ref_initialized_RangeInclusive_usize": 1,
    "u8s_to_MaybeUninit": 1,
    "MaybeUninit_to_u8s": 1,
    "u8s_to_array_mu": 3,
    "array_mu_to_u8s": 4,
    "array_type_layout": 12,
    "slice_full_borrow_to_prefix_array": 2,
    "ptr_within_limits_flatten": 3,
    "array_type_size_bound": 8,
}
# Definitions of the form `pred<..> <Type>.name(..) = ..;` (instances of a type predicate), by name.
# SHA-256 of the sorted lines (leading and trailing spaces removed) that contain each word.
LINE_SHA256 = {
    "type_pred_def": "3e0962dadcb262795a83647b15468af95b4ea1a2e93b73a321bfdf31faa5d7bb",
    "type_proj_def": "08db574c912c38e935a2e41e521bd92423b48cce68216d48f5d3b65da4fe9eba",
    "allow_dead_code": "de9a566cfe16efccba9a94922a7924b885d78946f20f9231f58572eca6841a52",
    "leak": "149969508caafc3847ce699eab7fbc0bec902d9e66be14e17825ff59ecb2d114",
    "array_share_ref_init": "5632cbcb365865f29498552b563f81501d399d466f8056ad5fc5a1d413dc8446",
    "array_ref_valid_len": "0fe8d7d71cfb7a5d07a95999e1a6d01ad34dd80f05e1fe4b1e82470813d5672f",
    "begin_local_array_share": "7081fbaa34facf4b7775efe6c9a143f52e4fbc8ce9bf0209144871077e227299",
    "begin_local_share_Range_usize": "305222d633be84d4741c272cfe18347ed805bedb9c09db1b0ebf303583a4361f",
    "begin_local_share_RangeInclusive_usize": "abdfbd3d3a0aa90f08e708e421c44f0991c766fed7f09d55432ec555c53f1e20",
    "copy_own_dup": "1b53158495fd47c1bbef6b590637f6d5df7fee38fd21357465a24ab598a1e875",
    "copy_foreach_dup": "eb28257b38db7b49af5866639348e8e6741ba972bc975759d2d615ad79a19f67",
    "copy_within_pre": "a09dcac0f86a89aafdf991b8c923bbac036d2a845a95c2c9d1dac0af96946a47",
    "open_copy_array_share": "a0e174a7bea81b2c74fe995aa237e41d28e1cd042ebadc18da493ab0e4aaca90",
    "immut_local_ref_initialized_Range_usize": "734f90eec34bdf37cd16bc7a9824962f3930ebd2ed9c547993cb324645687017",
    "immut_local_ref_initialized_RangeInclusive_usize": "230e049cfef9d3f6ff51054e85f8df46b0e36901079f0247887b3dce03cf59ed",
    "u8s_to_MaybeUninit": "7ee5ff34eeba83109bac7778aaea7b158378c9da098dfa0d53dc2c688f58cca2",
    "MaybeUninit_to_u8s": "d3b1a1a740445740e9cc87fe3e17864430ccd06d25f9347b406fa3bbb1f7e7ed",
    "u8s_to_array_mu": "6e9a868a745c00f43253a0d49e424e9d1d4fa3f9b64770bea88174b4224e343c",
    "array_mu_to_u8s": "55b5820382e8006d49859af0e6d28bdf9387e8f336096c2d906bbc4f4e54bf0e",
    "array_type_layout": "dbeee8e1e5be4ae2a1cb1d8e3c4029a7cd66a326ccd2244bc41934c6ff8faea2",
    "slice_full_borrow_to_prefix_array": "4f72c828d51f5bc4fdaa7dd7f84b2348aead173aab12a0bac0f67cc8f4d9e363",
    "ptr_within_limits_flatten": "bac78f57319eb77dfe6bfdc2c5d8e0d7fed466a87f928e1532a3d7d7e59a8981",
    "array_type_size_bound": "4bebdb87b6c563abf5bb9af98e5af1a85f108b020c39b65940a836ea61e4179e",
}
# SHA-256 of the items (see below) in which each trusted lemma with a side condition occurs.
ITEM_SHA256 = {
    "array_share_ref_init": "d74a21a24399e419376f017b84e9ca6ec1da6f812637259cb13841fa7555b510",
    "array_ref_valid_len": "75a1feb266d343a7970e8bf6037f7a1b5fd0d61c4837f5f5511b6e5b95ffed6d",
    "begin_local_array_share": "b0c4f4d169bb3f10ffe47221b56f0f79527901e0ee65dc957d78ad764f4e29b3",
    "begin_local_share_Range_usize": "74d4781ddac2e831bb12c7e26ef42169640e6dd538859203e49b5046ecc2444b",
    "begin_local_share_RangeInclusive_usize": "25c901822ae11189103ffb8d6a4ca7bd7ac4a70f827c48020f8b8bf8fe0221d2",
    "copy_own_dup": "e4e58af88310fbe29bffd167551a90b35b3f05869eeae1fd1937b5a37254e875",
    "copy_foreach_dup": "14ea9e6c62a8d803e85db4c6aa102be091bf5c215ab77181a54e0ec4cb56aded",
    "copy_within_pre": "a45ffc45721d785a9ee172a8f9aeb10ceb1d92130baae77136a556150bb868ff",
    "open_copy_array_share": "4d3e80f65f4a338f303440d708c294bb20b01bcf82ff98260b031b09fb278ba5",
    "immut_local_ref_initialized_Range_usize": "aa28c4ae2378dba356ae459d5bb5e98f0da1077b7732a4917ad17fcb74e0efe5",
    "immut_local_ref_initialized_RangeInclusive_usize": "61d605623024f9efb498310dc35b818a19577abf0905151c106c27cd37a7498a",
    "u8s_to_MaybeUninit": "c28f3e088051221e11b031881cc6d4203bd42eb48a57ede69db05345763b99e7",
    "MaybeUninit_to_u8s": "33093936bfdd75881f37b7b195079a022aa37140933889e88fd7ca49ee0a4e27",
    "u8s_to_array_mu": "b6df677284252205c1ec9a2dc52fb42c1759238141bbf3af5a4578cefb1944dc",
    "array_mu_to_u8s": "fa90ff0f2069c81c80259acf91be659e4ee73c9c051a49582d509dbba1c2f006",
    "array_type_layout": "fcfa1f991db931937097a86d96511edad5f857e6482b3732baa0b318ce1bf421",
    "slice_full_borrow_to_prefix_array": "65b64aa88bc06cf733ab8b88e314c69b5db05f421fad5d44687fce93efbfb878",
    "ptr_within_limits_flatten": "8ab2398c942a703f86a4fb79bcf69be59576eecbd9a16fae758a4ba70b5c5ef3",
    "array_type_size_bound": "0fbdeac673faf3442cbf724e341744c7d6ac03a02fa2a31536726319cfb1c246",
}
TYPE_PRED_INSTANCES = {"own": 1}
FORBIDDEN = [
    (r"(?<!kani::)\bassume\s*\(", "assume(...)"),
    (r"\bassume_correct\b", "assume_correct"),
    (r"__VeriFast_wrapper", "__VeriFast_wrapper"),
    (r"verifast\s*::\s*trusted", "#[verifast::trusted]"),
    (r"allow_assume", "allow_assume"),
    (r"ignore_ref_creation", "ignore_ref_creation"),
    (r"trusted_safe_trait_contract", "trusted_safe_trait_contract"),
    (r"#\s*!?\s*\[\s*path\b", "#[path]"),
    (r"\binclude(?:_str|_bytes)?\s*!", "include!"),
]
import bisect, hashlib, os, re, sys
errors = []

# Files. The trusted files are pinned by hash: a change to one of them is a change of what the proof assumes.
for path, want in sorted(PINNED_SHA256.items()):
    if os.path.islink(path) or not os.path.isfile(path):
        errors.append(f"{path}: not a regular file")
        continue
    got = hashlib.sha256(open(path, "rb").read()).hexdigest()
    if got != want:
        errors.append(f"{path}: sha256 is {got}, pinned is {want}. This file is part of what the proof assumes: "
                      "review the change, update TRUSTED-BASE.md, then update the pin in verify.sh")
sources = []
for dp, dns, fns in os.walk("verified"):
    for n in sorted(dns + fns):
        p = os.path.join(dp, n)
        if os.path.islink(p) or n.startswith("."):
            errors.append(f"{p}: a symbolic link or dot-file under verified/")
        elif n in fns and p.endswith(".rs"):
            sources.append(p)
        elif n in fns and p not in OTHER_FILES:
            errors.append(f"{p}: a file under verified/ that is neither a .rs file nor one of {sorted(OTHER_FILES)}")

# Text. VeriFast reads `//@` to the end of the line and `/*@ ... @*/` as annotations, wherever they start. Steps 2
# and 2b read `//@` only at the start of a line, and end a block at the first `@*/`. The rules below reject every
# text for which the two readings could differ.
texts = {}
for p in sorted(sources):
    try:
        t = open(p, "rb").read().decode("utf-8")
    except UnicodeDecodeError as e:
        errors.append(f"{p}: not UTF-8 ({e})")
        continue
    texts[p] = t
    for m in re.finditer(r"[^\n\x20-\x7e]", t):
        c = m.group(0)
        if c.isspace() or not c.isprintable():
            errors.append(f"{p}:{t.count(chr(10), 0, m.start()) + 1}: character U+{ord(c):04X}; "
                          "the only white space allowed is the space and the line feed")
            break
    for i, line in enumerate(t.split("\n"), 1):
        k = line.find("//@")
        if k >= 0 and line[:k].strip(" ") != "":
            errors.append(f"{p}:{i}: `//@` after other text on the line")
        if k >= 0 and "/*" in line[k:]:
            errors.append(f"{p}:{i}: `/*` in a `//@` line")
    pos = 0
    while True:
        a = t.find("/*@", pos)
        if a < 0:
            break
        b = t.find("@*/", a + 3)
        if b < 0:
            errors.append(f"{p}:{t.count(chr(10), 0, a) + 1}: `/*@` without `@*/`")
            break
        if "/*" in t[a + 3:b] or "*/" in t[a + 3:b]:
            errors.append(f"{p}:{t.count(chr(10), 0, a) + 1}: a comment delimiter inside this `/*@ ... @*/` block")
        pos = b + 3
    if t.count("/*@") != t.count("@*/"):
        errors.append(f"{p}: {t.count('/*@')} `/*@` but {t.count('@*/')} `@*/`")
    for rx, what in FORBIDDEN:
        for m in re.finditer(rx, t):
            errors.append(f"{p}:{t.count(chr(10), 0, m.start()) + 1}: forbidden: {what}")

# Counts over the whole text of verified/**/*.rs, comments and strings included, so that no spelling or position
# of a word escapes them. A change of a count must be made here and in the documents together.
whole = "\n".join(texts[p] for p in sorted(texts))
counts = {}
for word, want in WORD_COUNTS.items():
    counts[word] = len(re.findall(r"(?<![A-Za-z0-9_])" + re.escape(word) + r"(?![A-Za-z0-9_])", whole))
    if counts[word] != want:
        errors.append(f"the word `{word}` occurs {counts[word]} times in verified/**/*.rs, expected {want}")

# Lines. The counts do not see a change inside a line, such as other arguments for a call of a trusted lemma
# with a side condition or one more chunk in a `leak` command. Every line that contains one of these words is
# pinned: the SHA-256 of the sorted lines is fixed here, so such a change is also a change of this script.
for word, want in LINE_SHA256.items():
    rx = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(word) + r"(?![A-Za-z0-9_])")
    lines = sorted(l.strip(" ") for l in whole.split("\n") if rx.search(l))
    got = hashlib.sha256("\n".join(lines).encode()).hexdigest()
    if got != want:
        errors.append(f"the lines that contain `{word}` changed (sha256 {got}, pinned {want}); they are now:\n    "
                      + "\n    ".join(lines))

# Items. A line pin does not see a call that moves to another function, nor a change on a line next to the call that
# the side condition depends on. For each trusted lemma with a side condition (ITEM_SHA256), the whole text of every
# item in which its name occurs is pinned as well: from the header line of the `fn`, `lem`, `lem_auto`, `fix`, `pred`
# or `pred_ctor` at or before the occurrence to the next such header line, with the file name.
ITEM_HEADER = re.compile(r"(?m)^[ ]*(?://@[ ]*)?(?:pub(?:\([^)\n]*\))?[ ]+)?(?:const[ ]+)?(?:unsafe[ ]+)?"
                         r"(?:fn|lem|lem_auto|fix|pred|pred_ctor)[ ]+[A-Za-z_]")
def item_texts(texts, word):
    rx = re.compile(r"(?<![A-Za-z0-9_])" + re.escape(word) + r"(?![A-Za-z0-9_])")
    out = []
    for p in sorted(texts):
        t = texts[p]
        starts = [m.start() for m in ITEM_HEADER.finditer(t)]
        seen = set()
        for m in rx.finditer(t):
            i = bisect.bisect_right(starts, m.start()) - 1
            a = starts[i] if i >= 0 else 0
            b = starts[i + 1] if i + 1 < len(starts) else len(t)
            if (a, b) not in seen:
                seen.add((a, b))
                out.append(p + "\n" + t[a:b])
    return out
for word, want in ITEM_SHA256.items():
    items = item_texts(texts, word)
    got = hashlib.sha256("\n\x00\n".join(items).encode()).hexdigest()
    if got != want:
        errors.append(f"the items that contain `{word}` changed (sha256 {got}, pinned {want}); they start with:\n    "
                      + "\n    ".join(i.split("\n")[0] + ": " + i.split("\n")[1].strip(" ") for i in items))

# Instances of type predicates. `pred<..> <Type>.own(..)` and `.share(..)` come with proof obligations; an instance
# of another type predicate (one declared in std_extra.rsspec) is a definition that VeriFast takes as given, like a
# `type_pred_def`. The number of instances per predicate name is fixed here.
import collections
inst = dict(collections.Counter(
    m.group(1) for m in re.finditer(r"(?<![A-Za-z0-9_])pred\s*<[^;={}]*?\.\s*([A-Za-z0-9_]+)\s*\(", whole)))
if inst != TYPE_PRED_INSTANCES:
    errors.append(f"type predicate instances `pred<..> <Type>.name(..)` by name: {inst}, expected {TYPE_PRED_INSTANCES}")

if errors:
    for e in errors:
        print("ERROR: " + e, file=sys.stderr)
    sys.exit(1)
print(f"OK: verified/ is in normal form ({len(texts)} .rs files); pinned: {sorted(PINNED_SHA256)}; word counts: {counts}; lines pinned for {len(LINE_SHA256)} words; items pinned for {len(ITEM_SHA256)} words; type predicate instances: {inst}")
PY
)

# 3. Build (or reuse a cached build of) the locally patched VeriFast 26.10 and the standalone core sysroot.
#    The proof does not verify with the stock VeriFast 26.10 release.
VF_OUT_DIR="${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch17}"
bash "$SCRIPT_DIR/verifast-patches/build.sh" "$VF_OUT_DIR"
bash "$SCRIPT_DIR/build-sysroot.sh"

TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
RUSTC="$(rustup which --toolchain "$TOOLCHAIN" rustc)"
HOST_TRIPLE="$("$RUSTC" -vV | sed -n 's/^host: //p')"
RUST_TOOLCHAIN_LIB="$("$RUSTC" --print sysroot)/lib"
SYSROOT_DIR="${VF_SYSROOT_DIR:-$REPO_ROOT/library/target/vf_sysroot_slice_mod}"
LIB_DIR="$SYSROOT_DIR/lib/rustlib/$HOST_TRIPLE/lib"
VF_BIN="$VF_OUT_DIR/bin"

export LD_LIBRARY_PATH="$VF_BIN:$RUST_TOOLCHAIN_LIB${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

TMP_OUT="$(mktemp -d)"
trap 'rm -rf "$TMP_OUT"' EXIT

# The methods of all five GetDisjointMutIndex impls (usize, Range<usize>, RangeInclusive<usize>, and
# core::range::{Range, RangeInclusive}<usize>); each must be checked against the trait's specification ("Function prototype implementation check"), not only against its own contract.
REQUIRED_TRAIT_IMPLS=(
  "slice::<usize as slice::GetDisjointMutIndex>::is_in_bounds"
  "slice::<usize as slice::GetDisjointMutIndex>::is_overlapping"
  "slice::<core::ops::Range<usize> as slice::GetDisjointMutIndex>::is_in_bounds"
  "slice::<core::ops::Range<usize> as slice::GetDisjointMutIndex>::is_overlapping"
  "slice::<core::ops::RangeInclusive<usize> as slice::GetDisjointMutIndex>::is_in_bounds"
  "slice::<core::ops::RangeInclusive<usize> as slice::GetDisjointMutIndex>::is_overlapping"
  "slice::<core::range::Range<usize> as slice::GetDisjointMutIndex>::is_in_bounds"
  "slice::<core::range::Range<usize> as slice::GetDisjointMutIndex>::is_overlapping"
  "slice::<core::range::RangeInclusive<usize> as slice::GetDisjointMutIndex>::is_in_bounds"
  "slice::<core::range::RangeInclusive<usize> as slice::GetDisjointMutIndex>::is_overlapping"
)

# All 37 Challenge 17 targets + verified helpers (slice/raw.rs + slice/rotate.rs)
REQUIRED_FNS=(
  # Part 1: 10 unsafe functions
  "slice::<impl [T]>::get_unchecked"
  "slice::<impl [T]>::get_unchecked_mut"
  "slice::<impl [T]>::swap_unchecked"
  "slice::<impl [T]>::as_chunks_unchecked"
  "slice::<impl [T]>::as_chunks_unchecked_mut"
  "slice::<impl [T]>::split_at_unchecked"
  "slice::<impl [T]>::split_at_mut_unchecked"
  "slice::<impl [T]>::align_to"
  "slice::<impl [T]>::align_to_mut"
  "slice::<impl [T]>::get_disjoint_unchecked_mut"
  # Part 2: 27 safe abstractions (26 pub + private get_disjoint_check_valid)
  "slice::<impl [T]>::first_chunk"
  "slice::<impl [T]>::first_chunk_mut"
  "slice::<impl [T]>::split_first_chunk"
  "slice::<impl [T]>::split_first_chunk_mut"
  "slice::<impl [T]>::split_last_chunk"
  "slice::<impl [T]>::split_last_chunk_mut"
  "slice::<impl [T]>::last_chunk"
  "slice::<impl [T]>::last_chunk_mut"
  "slice::<impl [T]>::reverse"
  "slice::<impl [T]>::as_chunks"
  "slice::<impl [T]>::as_rchunks"
  "slice::<impl [T]>::as_chunks_mut"
  "slice::<impl [T]>::split_at_checked"
  "slice::<impl [T]>::split_at_mut_checked"
  "slice::<impl [T]>::binary_search_by"
  "slice::<impl [T]>::partition_dedup_by"
  "slice::<impl [T]>::rotate_left"
  "slice::<impl [T]>::rotate_right"
  "slice::<impl [T]>::copy_from_slice"
  "slice::<impl [T]>::copy_within"
  "slice::<impl [T]>::swap_with_slice"
  "slice::<impl [T]>::as_simd"
  "slice::<impl [T]>::as_simd_mut"
  "slice::<impl [T]>::get_disjoint_mut"
  "slice::<impl [[T; N]]>::as_flattened"
  "slice::<impl [[T; N]]>::as_flattened_mut"
  "slice::get_disjoint_check_valid"
  # Internal helpers and submodules (raw.rs, rotate.rs)
  "slice::<impl [T]>::reverse::revswap"
  "slice::<impl [T]>::align_to_offsets"
  "slice::<impl [T]>::align_to_offsets::gcd"
  "slice::copy_from_slice_impl"
  "slice::copy_from_slice_impl::len_mismatch_fail"
  "slice::raw::from_raw_parts"
  "slice::raw::from_raw_parts_mut"
  "slice::rotate::ptr_rotate"
  "slice::rotate::ptr_rotate_dispatch"
  "slice::rotate::ptr_rotate_memmove"
  "slice::rotate::ptr_rotate_gcd"
  "slice::rotate::ptr_rotate_swap"
  "slice::rotate::const_min"
  # GetDisjointMutIndex (used by get_disjoint_mut / get_disjoint_check_valid): the trait's specifications are checked
  # against the safe-function contract, and each impl is checked against the trait's specification
  'slice::GetDisjointMutIndex::is_in_bounds$safe_check'
  'slice::GetDisjointMutIndex::is_overlapping$safe_check'
  "${REQUIRED_TRAIT_IMPLS[@]}"
)

# All 26 pub safe abstractions must also pass RustBelt safety_proof prototype check
REQUIRED_SAFETY_PROOFS=(
  "slice::<impl [T]>::first_chunk"
  "slice::<impl [T]>::first_chunk_mut"
  "slice::<impl [T]>::split_first_chunk"
  "slice::<impl [T]>::split_first_chunk_mut"
  "slice::<impl [T]>::split_last_chunk"
  "slice::<impl [T]>::split_last_chunk_mut"
  "slice::<impl [T]>::last_chunk"
  "slice::<impl [T]>::last_chunk_mut"
  "slice::<impl [T]>::reverse"
  "slice::<impl [T]>::as_chunks"
  "slice::<impl [T]>::as_rchunks"
  "slice::<impl [T]>::as_chunks_mut"
  "slice::<impl [T]>::split_at_checked"
  "slice::<impl [T]>::split_at_mut_checked"
  "slice::<impl [T]>::binary_search_by"
  "slice::<impl [T]>::partition_dedup_by"
  "slice::<impl [T]>::rotate_left"
  "slice::<impl [T]>::rotate_right"
  "slice::<impl [T]>::copy_from_slice"
  "slice::<impl [T]>::copy_within"
  "slice::<impl [T]>::swap_with_slice"
  "slice::<impl [T]>::as_simd"
  "slice::<impl [T]>::as_simd_mut"
  "slice::<impl [T]>::get_disjoint_mut"
  "slice::<impl [[T; N]]>::as_flattened"
  "slice::<impl [[T; N]]>::as_flattened_mut"
)

# 4 & 5. Dual-mode VeriFast verification + completeness check + refinement-checker
for MODE in on off; do
  echo "=== Verifying core::slice (debug-assertions=$MODE) ==="
  RUSTC_ARGS="--edition=2024 --crate-type=lib --crate-name=vrs_slice_mod --out-dir $TMP_OUT -C debug-assertions=$MODE --extern core=$LIB_DIR/libcore_noslice.rlib --extern safety=$LIB_DIR/libsafety.so -L dependency=$LIB_DIR -Z force-unstable-if-unmarked -A warnings"
  VF_LOG="$TMP_OUT/vf-$MODE.log"

  "$VF_BIN/verifast" -verbose 1 -ignore_unwind_paths -skip_specless_fns \
    -extern_spec "std=$SCRIPT_DIR/verified/std_extra.rsspec" \
    -rustc_args "$RUSTC_ARGS" verified/lib.rs > "$VF_LOG" 2>&1 || {
      # The message first (VeriFast prints the source lines of the failing function after it), then the end of the log.
      grep -n -m 5 "rror" "$VF_LOG" | cut -c1-1000 >&2 || true
      tail -n 60 "$VF_LOG" >&2
      exit 1
    }
  grep "0 errors found" "$VF_LOG"

  # The functions of verified/ that VeriFast verified must be exactly those listed in verified-functions.txt (the
  # names printed by `-verbose 1`, sorted; a name printed n times is listed n times). Under -skip_specless_fns a function that
  # loses its contract is skipped without an error; this comparison reports it. After a deliberate change of the
  # set of verified functions, regenerate the file with VF_UPDATE_FUNCTION_LIST=1 (written in the
  # debug-assertions=on run; the debug-assertions=off run is then compared with it). Such a run does not check the
  # list, so it ends with exit status 3.
  python3 - "$VF_LOG" "$SCRIPT_DIR/verified-functions.txt" "${VF_UPDATE_FUNCTION_LIST:-0}" "$MODE" <<'PY'
import collections, re, sys
log, lst, update, mode = sys.argv[1:5]
# A log line is "<seconds>s: <file>(<position>): Verifying function '<name>'". Functions of VeriFast's own
# library files (an absolute path) are left out; those of this proof have a path under verified/.
names = []
for line in open(log, errors="replace"):
    if "Verifying function '" in line:
        m = re.match(r"^\s*[0-9.]+s: (.+?)\([0-9][^()]*\): Verifying function '(.*)'\s*$", line)
        if not m:
            sys.exit(f"ERROR: unexpected line in the VeriFast log: {line!r}")
        if m.group(1).startswith("verified/"):
            names.append(m.group(2))
        elif not m.group(1).startswith("/"):
            sys.exit(f"ERROR: the VeriFast log names a function of a file that is neither under verified/ nor a VeriFast library file: {line!r}")
if not names:
    sys.exit("ERROR: the VeriFast log names no verified function under verified/")
if update == "1" and mode == "on":
    open(lst, "w").write("".join(n + "\n" for n in sorted(names)))
    print(f"Wrote {len(names)} function names to verified-functions.txt")
    sys.exit(0)
want = [l.rstrip("\n") for l in open(lst) if l.strip()]
got, exp = collections.Counter(names), collections.Counter(want)
if got != exp:
    for n in sorted((exp - got).elements()):
        print(f"ERROR: listed in verified-functions.txt but not verified (debug-assertions={mode}): {n}", file=sys.stderr)
    for n in sorted((got - exp).elements()):
        print(f"ERROR: verified but not listed in verified-functions.txt (debug-assertions={mode}): {n}", file=sys.stderr)
    sys.exit(1)
print(f"OK: VeriFast verified exactly the {len(names)} functions listed in verified-functions.txt (debug-assertions={mode}).")
PY

  # Check every target function was verified (not silently skipped)
  for fn in "${REQUIRED_FNS[@]}"; do
    if ! grep -Fq "Verifying function '$fn'" "$VF_LOG"; then
      echo "ERROR: Expected verified function missing from log (debug-assertions=$MODE): $fn" >&2
      exit 1
    fi
  done

  # Check every GetDisjointMutIndex impl was checked against the trait's specification
  python3 - "$VF_LOG" "${REQUIRED_TRAIT_IMPLS[@]}" <<'PY'
import sys
log_path = sys.argv[1]
required = set(sys.argv[2:])
found = set()
for line in open(log_path):
    if "Function prototype implementation check" in line and "Function '" in line:
        found.add(line.split("Function '", 1)[1].split("'", 1)[0])
missing = sorted(required - found)
if missing:
    print("ERROR: Missing trait specification check for:", missing, file=sys.stderr)
    sys.exit(1)
print(f"Trait impl check PASSED: all {len(required)}/{len(required)} GetDisjointMutIndex impl methods checked against the trait's specification")
PY

  # Check every pub safe abstraction passed safety_proof prototype check
  python3 - "$VF_LOG" "${REQUIRED_SAFETY_PROOFS[@]}" <<'PY'
import sys
log_path = sys.argv[1]
required = set(sys.argv[2:])
found = set()
prev = ""
for line in open(log_path):
    if "Verifying function '" in line:
        fn = line.split("Verifying function '", 1)[1].split("'", 1)[0]
        if "Function prototype implementation check" in prev:
            found.add(fn)
    if "Verifying function '" in line or "Function prototype implementation check" in line:
        prev = line
missing = sorted(required - found)
if missing:
    print("ERROR: Missing safety_proof prototype check for:", missing, file=sys.stderr)
    sys.exit(1)
print(f"Completeness check PASSED: all {len(required)}/26 pub safe safety_proof checks verified")
PY

  "$VF_BIN/refinement-checker" --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs
done

if [ "${VF_UPDATE_FUNCTION_LIST:-0}" = "1" ]; then
  echo "verified-functions.txt was regenerated by this run, so this run did not check it. Run verify.sh again without VF_UPDATE_FUNCTION_LIST." >&2
  exit 3
fi

echo "Challenge 17 (core::slice): ALL 37/37 targets + 6 rotate.rs functions + 10 GetDisjointMutIndex impl methods verified and refinement-checked (debug-assertions=on and off)."
