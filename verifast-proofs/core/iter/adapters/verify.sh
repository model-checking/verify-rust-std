#!/usr/bin/env bash
# Complete verification script for Challenge 16 (core::iter::adapters).
# Verifies:
#   1. Byte-identity of all 13 original/iter/adapters/*.rs files vs library/core/src/iter/adapters/
#   2. Zero assume_correct, zero __VeriFast_wrapper, zero #[verifast::trusted], zero ignore_ref_creation,
#      zero assume(...), and zero bodyless lemmas in verified/**/*.rs
#   2b. Every lemma declaration in verified/**/*.rs is parsed and needs a body; the type_pred_def /
#      type_proj_def set is compared; the calls of the trusted lemmas with a side condition are counted
#   2c. Normal form of verified/, SHA-256 pins of the trusted files, word counts, line and item pins
#   3. VeriFast (WITHOUT -allow_assume and WITHOUT -allow_dead_code) under BOTH
#      -C debug-assertions=on AND -C debug-assertions=off
#   4. Completeness check: all 25 live Challenge 16 targets (8 Part 1 + 17 Part 2) plus all
#      helper closures and Drop guards appear in VeriFast -verbose 1 output (debug-assertions=on run only)
#   5. refinement-checker under BOTH -C debug-assertions=on AND -C debug-assertions=off
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"
cd "$SCRIPT_DIR"

ADAPTER_FILES=(
  array_chunks.rs
  cloned.rs
  copied.rs
  enumerate.rs
  filter.rs
  filter_map.rs
  fuse.rs
  map.rs
  map_windows.rs
  skip.rs
  step_by.rs
  take.rs
  zip.rs
)

echo "=== 1. Checking byte-identity against library/core/src/iter/adapters/ ==="
for f in "${ADAPTER_FILES[@]}"; do
  if ! diff -u "$REPO_ROOT/library/core/src/iter/adapters/$f" "original/iter/adapters/$f"; then
    echo "ERROR: original/iter/adapters/$f differs from library/core/src/iter/adapters/$f!" >&2
    exit 1
  fi
done
echo "OK: All ${#ADAPTER_FILES[@]} files in original/iter/adapters/ are byte-identical to library/core/src/iter/adapters/."

echo "=== 2. Checking zero forbidden directives / zero assume(...) in verified/, zero bodyless lemmas in verified/**/*.rs (std_extra.rsspec is not scanned for lemmas) ==="
if grep -rnE 'assume_correct|__VeriFast_wrapper|#\[verifast::trusted\]|ignore_ref_creation|allow_ignore_ref_creation|-allow_assume|-allow_dead_code|trusted_safe_trait_contract' verified/; then
  echo "ERROR: Forbidden directive found in verified/!" >&2
  exit 1
fi
if grep -rn '\bassume(' verified/ | grep -v 'kani::assume('; then
  echo "ERROR: VeriFast assume(...) found in verified/!" >&2
  exit 1
fi
# 2b. Every lemma in verified/**/*.rs has a body, the type_pred_def/type_proj_def set is the expected one, and the calls
#     of the trusted lemmas with a side condition (EXPECTED_CALLS) are counted.
python3 - <<'PY'
EXPECTED_LEMMAS = 98
EXPECTED_TYPE_DEFS = [
    'type_pred_def for<T, N> <[T; N]>.own = Array_own::<T, N>;',
    'type_pred_def for<T, N> <[T; N]>.share = Array_share::<T, N>;',
    'type_pred_def for<T, N> <[T; N]>.full_borrow_content = Array_full_borrow_content::<T, N>;',
    'type_pred_def for<I, F> <iter::adapters::filter_map::FilterMap<I, F>>.iter_upper_bound = filter_map_upper_bound::<I, F>;',
    'type_pred_def for<I> <iter::adapters::take::Take<I>>.iter_upper_bound = take_upper_bound::<I>;',
    'type_pred_def for<I> <iter::adapters::take::Take<I>>.trusted_len_owned = take_tl_owned::<I>;',
    'type_pred_def for<A, B> <iter::adapters::zip::Zip<A, B>>.iter_upper_bound = zip_upper_bound::<A, B>;',
    'type_pred_def for<A, B> <iter::adapters::zip::Zip<A, B>>.zip_hint_state = zip_state_with_hint::<A, B>;',
    'type_pred_def for<A, B> <iter::adapters::zip::Zip<A, B>>.zip_hint_tl_pre = zip_tl_pre::<A, B>;',
    'type_pred_def for<A, B> <iter::adapters::zip::Zip<A, B>>.zip_hint_tl_post = zip_tl_post::<A, B>;',
]
# Calls, in verified/**/*.rs, of trusted lemmas that have a side condition VeriFast does not check
# (TRUSTED-BASE.md). A new call fails this step until it is counted here and justified there.
EXPECTED_CALLS = {
    'immut_local_share': 1,
    'tra_active_borrow_share': 9,
    'tra_active_to_own_for_drop': 7,
    'copy_share_open': 1,
    'array_type_size_bound': 4,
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
# immut_local_share is sound only for the address of an immutable local (std_extra.rsspec). VeriFast cannot check
# that. This check fails closed: every line that contains the lemma name must be exactly
# `//@ std::iter::immut_local_share::<...>(k, t, &x);`. The nearest binding of `x` before it must be `let x` or a
# closure parameter `|x|`, and between that binding and the call (comments removed) `x` may occur only as `&x`
# or as an argument after a comma. That excludes `mut x`, a raw pointer to `x`, and any use the check does not know.
IMMUT_CALL = re.compile(r"[ \t]*//@ std::iter::immut_local_share::<[^;()]*>\([A-Za-z0-9_]+, [A-Za-z0-9_]+, &([A-Za-z_][A-Za-z0-9_]*)\);")
def immut_local_problems(text):
    problems = []
    offset = 0
    for line in text.split("\n"):
        here, offset = offset, offset + len(line) + 1
        if not re.search(r"\bimmut_local_share\b", line):
            continue
        m = IMMUT_CALL.fullmatch(line)
        if not m:
            problems.append(f"{line.strip()}: the line must be exactly `//@ std::iter::immut_local_share::<...>(k, t, &x);`")
            continue
        x = m.group(1)
        binds = list(re.finditer(r"\blet\s+" + x + r"\b|\|" + x + r"\|", text[:here]))
        if not binds:
            problems.append(f"{line.strip()}: no `let {x}` or `|{x}|` before the call")
            continue
        code = re.sub(r"//(?!@)[^\n]*", "", text[binds[-1].end():here])
        uses = [code[max(0, u.start() - 2):u.start()] for u in re.finditer(r"(?<![A-Za-z0-9_])" + x + r"(?![A-Za-z0-9_])", code)]
        bad = [u for u in uses if not (u.endswith("&") or u == ", ")]
        if bad:
            problems.append(f"{line.strip()}: between its binding and the call `{x}` must occur only as `&{x}` or `, {x}` "
                            f"(text before each occurrence: {uses})")
    return problems
_ok = "f(|element| {\n    g(t, element);\n    //@ std::iter::immut_local_share::< <I as iter::Iterator>::Item>(k, t, &element);\n})"
assert immut_local_problems(_ok) == []
assert immut_local_problems("let x = 1;\n//@ std::iter::immut_local_share::<u8>(k, t, &x);") == []
for _old, _new in (("|element|", "|mut element|"), ("|element|", "|other|"), ("|element|", "|(mut element, y)|"),
                   ("&element);", "p);"), ("&element);", "(&element));"), ("(k, t,", " (k, t,"), ("//@ std", "let y = 1; //@ std"),
                   ("{\n", "{\n    let p = &raw const element;\n"), ("{\n", "{\n    let p = &raw const (element);\n"),
                   ("{\n", "{\n    let mut element = element;\n"), ("{\n", "{\n    let\n    mut element = h();\n"),
                   ("{\n", "{\n    m!(element);\n"), ("{\n", "{\n    let p = &mut element;\n")):
    assert _old in _ok and len(immut_local_problems(_ok.replace(_old, _new, 1))) == 1, (_old, _new)
assert len(immut_local_problems("let mut x = 1;\n//@ std::iter::immut_local_share::<u8>(k, t, &x);")) == 1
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
echo "OK: Zero assume_correct, zero __VeriFast_wrapper, zero #[verifast::trusted], zero ignore_ref_creation and zero assume(...) in verified/."

# 2c. Normal form of verified/ and pins. Steps 2 and 2b read the sources as text. This step rejects every text that
#     VeriFast could read differently from them, pins the trusted files by hash, and counts, over the whole text
#     (comments included), the words that TRUSTED-BASE.md gives numbers for. Every rule fails closed.
(cd "$SCRIPT_DIR" && python3 -I - <<'PY'
PINNED_SHA256 = {
    "verified/std_extra.rsspec":
        "7286802028e439a948cbe3229621c645d42fe2488335bcf70e51d280cdc5781b",
    "trusted-safe-trait-contracts.txt":
        "d114579b516e2c0b411bd62c74944b7dd203901dd409e7aee680f9c469979382",
}
OTHER_FILES = {"verified/std_extra.rsspec"}  # the only file under verified/ that is not a .rs file
WORD_COUNTS = {
    "lem": 98,
    "lem_auto": 0,
    "type_pred_def": 10,
    "type_proj_def": 0,
    "allow_dead_code": 48,
    "leak": 24,
    "immut_local_share": 1,
    "immut_local_unshare": 1,
    "tra_active_borrow_share": 9,
    "tra_active_to_own_for_drop": 7,
    "copy_share_open": 1,
    "TryForEachFn": 2,
    "cf_is_continue": 4,
    "array_type_size_bound": 4,
    "flatten_2xN_mu": 5,
    "unflatten_2xN_mu": 5,
}
# Definitions of the form `pred<..> <Type>.name(..) = ..;` (instances of a type predicate), by name.
# SHA-256 of the sorted lines (leading and trailing spaces removed) that contain each word.
LINE_SHA256 = {
    "type_pred_def": "579ffbf0f0fac2bedfa03c4533989e41ba01d56572bff08fa4fdd10c842d1cdc",
    "type_proj_def": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "allow_dead_code": "d684b18fc51d988490fb53b482abce346419152d8a45a8dd6da89b444f30cc8e",
    "leak": "9d4d62571bb2e1fbe818added5ee108cabc94fcdcd036874bcb02a98c04f8689",
    "immut_local_share": "25aa64a5ec180a28e29a9a6a736687200a11eb8c69c71b602bc888218e60d70a",
    "immut_local_unshare": "c37f5192a49081cd5b0f9112ac7f0da6e97e1a7b471bbb9435e49ab9596541c2",
    "tra_active_borrow_share": "843640f61cc0a1cdd12dbe861e3d54d5c3dac9453cf04e6ee69e0dfd49e49a00",
    "tra_active_to_own_for_drop": "d53f80870aedfac21cc76543ad91e9c85a6d4957bede57365d236706002f30a0",
    "copy_share_open": "d68dbd623b624237ccc5a0d48c0ba971002f90771b19d2e501e025d924ebfb0d",
    "TryForEachFn": "a5f9be3e3225a2bbfe1adaefd5df81ddec0729c10719db6ed9a52bf7816c19c7",
    "cf_is_continue": "1662bbcdc48143a67f5499f0e57ac8f2b78bc867e0b92fab5dd1eb4099d9cf59",
    "array_type_size_bound": "d46afc2f646992cb692e154a790613ab2c2fc985438a4bd46be374cefdffb0c3",
    "flatten_2xN_mu": "88cc2e3a8a3bfe051c42fc8ae44b54fa0e337b02ba087b41d7e26817af0a5de7",
    "unflatten_2xN_mu": "a3f7122068dbb7ca3768393f276469c0221a416b9abb4f8da299516434102102",
}
# SHA-256 of the items (see below) in which each trusted lemma with a side condition occurs.
ITEM_SHA256 = {
    "immut_local_share": "04b700d112ed2439ae3928ad3c5ca62e7ba64fa9a44bef0b1e0f1afe528667b7",
    "immut_local_unshare": "04b700d112ed2439ae3928ad3c5ca62e7ba64fa9a44bef0b1e0f1afe528667b7",
    "tra_active_borrow_share": "9cfa3968870aeb7a3fb9fce82193381a009b38b3473a1ebc9bbaca27bf2e04bc",
    "tra_active_to_own_for_drop": "adaa511ba8e08464cd63520160f9b34a6bf37aa8eccfc831447a9010fee01439",
    "copy_share_open": "661706d5ec95258f3367595af702f659a53dc6b61a7cbd4dd1ac8eb50a7c4b18",
    "TryForEachFn": "cabe9e67749114b0833d6508b9790f5be78d6d687413f101e0b0175ba950eb8b",
    "cf_is_continue": "60b75a39d6393152aa1e578734823d4cb8a5b7c5f16999e11aa443e7a7d9e454",
    "array_type_size_bound": "707a1db6df26a90bfed65170e8340efab1007656c773d069cade7a702c1a56d5",
    "flatten_2xN_mu": "b1c26aaaded420eeaf9d56ef1a590620900ac4dbe7fc8f9a000fd987328bbc8b",
    "unflatten_2xN_mu": "000dc341d15ddd790cca3758566330567f7c4b3946e5c8bc2eaac0ddcc0a8e5f",
}
TYPE_PRED_INSTANCES = {"own": 17, "share": 1}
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

echo "=== 3. Ensuring patched VeriFast 26.10 toolchain and sysroot ==="
VF_CH16_HOME="${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch16}"
bash "$SCRIPT_DIR/verifast-patches/build.sh" "$VF_CH16_HOME"
VERIFAST_BIN="$VF_CH16_HOME/bin/verifast"
REFINEMENT_CHECKER_BIN="$VF_CH16_HOME/bin/refinement-checker"
export PATH="$VF_CH16_HOME/bin:$PATH"
export LD_LIBRARY_PATH="$VF_CH16_HOME/bin${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

# Explicit specs on safe methods of public traits that are trusted to hold for
# implementations in other crates (see trusted-safe-trait-contracts.txt).
TRUSTED_TRAIT_CONTRACT_ARGS=()
while read -r m; do
  case "$m" in ''|'#'*) continue ;; esac
  TRUSTED_TRAIT_CONTRACT_ARGS+=(-trusted_safe_trait_contract "$m")
done < "$SCRIPT_DIR/trusted-safe-trait-contracts.txt"

TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
export RUSTUP_TOOLCHAIN="$TOOLCHAIN"
RUSTC="$(rustup which --toolchain "$TOOLCHAIN" rustc)"
HOST_TRIPLE="$("$RUSTC" -vV | sed -n 's/^host: //p')"
SYSROOT_DIR="${VF_SYSROOT_DIR:-$REPO_ROOT/library/target/vf_sysroot_iter_adapters}"
SYSROOT_LIB="$SYSROOT_DIR/lib/rustlib/$HOST_TRIPLE/lib"
bash "$SCRIPT_DIR/build-sysroot.sh"

BASE_RUSTC_ARGS="--edition=2024 --crate-type=lib --extern core=$SYSROOT_LIB/libcore_noenum.rlib --extern safety=$SYSROOT_LIB/libsafety.so -L dependency=$SYSROOT_LIB -Z force-unstable-if-unmarked -A warnings"

TMPLOG="$(mktemp)"
trap 'rm -f "$TMPLOG"' EXIT

for DBG in on off; do
  RUSTC_ARGS="$BASE_RUSTC_ARGS -C debug-assertions=$DBG"
  echo "=== 4. Running VeriFast (WITHOUT -allow_assume / -allow_dead_code, -C debug-assertions=$DBG) ==="
  "$VERIFAST_BIN" -verbose 1 -rustc_args "$RUSTC_ARGS" -extern_spec "std=verified/std_extra.rsspec" -skip_specless_fns -ignore_unwind_paths "${TRUSTED_TRAIT_CONTRACT_ARGS[@]}" verified/lib.rs > "$TMPLOG" 2>&1 || {
    if grep -q "error:\|dead code" "$TMPLOG"; then
      grep -n -C 4 "error:\|dead code" "$TMPLOG" | head -n 80 >&2
    else
      tail -n 60 "$TMPLOG" >&2
    fi
    exit 1
  }
  SUMMARY="$(grep '0 errors found' "$TMPLOG" | tail -n 1 || true)"
  if [ -z "$SUMMARY" ]; then
    tail -n 60 "$TMPLOG" >&2
    echo "ERROR: VeriFast did not report '0 errors found' (debug-assertions=$DBG)!" >&2
    exit 1
  fi
  echo "OK: $SUMMARY (debug-assertions=$DBG)"

  # The functions of verified/ that VeriFast verified must be exactly those listed in verified-functions.txt (the
  # names printed by `-verbose 1`, sorted; a name printed n times is listed n times). Under -skip_specless_fns a function that
  # loses its contract is skipped without an error; this comparison reports it. After a deliberate change of the
  # set of verified functions, regenerate the file with VF_UPDATE_FUNCTION_LIST=1 (written in the
  # debug-assertions=on run; the debug-assertions=off run is then compared with it). Such a run does not check the
  # list, so it ends with exit status 3.
  python3 - "$TMPLOG" "$SCRIPT_DIR/verified-functions.txt" "${VF_UPDATE_FUNCTION_LIST:-0}" "$DBG" <<'PY'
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

  if [ "$DBG" = "on" ]; then
    echo "=== 5. Checking completeness of all 25 live Challenge 16 targets + closures/guards ==="
    python3 - "$TMPLOG" <<'PY'
import sys
vf_out = open(sys.argv[1]).read()
targets = [
    # Part 1: 8 live unsafe trait methods (Cloned/Map::next_unchecked removed upstream in #687)
    "iter::adapters::cloned::<iter::adapters::cloned::Cloned<I> as iter::Iterator>::__iterator_get_unchecked",
    "iter::adapters::copied::<iter::adapters::copied::Copied<I> as iter::Iterator>::__iterator_get_unchecked",
    "iter::adapters::enumerate::<iter::adapters::enumerate::Enumerate<I> as iter::Iterator>::__iterator_get_unchecked",
    "iter::adapters::fuse::<iter::adapters::fuse::Fuse<I> as iter::Iterator>::__iterator_get_unchecked",
    "iter::adapters::map::<iter::adapters::map::Map<I, F> as iter::Iterator>::__iterator_get_unchecked",
    "iter::adapters::skip::<iter::adapters::skip::Skip<I> as iter::Iterator>::__iterator_get_unchecked",
    "iter::adapters::zip::<iter::adapters::zip::Zip<A, B> as iter::Iterator>::__iterator_get_unchecked",
    "iter::adapters::zip::<iter::adapters::zip::Zip<A, B> as iter::adapters::zip::ZipImpl<A, B>>::get_unchecked",
    # Part 2: 17 live safe functions containing unsafe blocks
    "iter::adapters::step_by::StepBy::<I>::original_step",
    "iter::adapters::take::<iter::adapters::take::Take<I> as iter::adapters::take::SpecTake>::spec_fold",
    "iter::adapters::take::<iter::adapters::take::Take<I> as iter::adapters::take::SpecTake>::spec_for_each",
    "iter::adapters::zip::<iter::adapters::zip::Zip<A, B> as iter::adapters::zip::ZipImpl<A, B>>::fold",
    "iter::adapters::zip::<iter::adapters::zip::Zip<A, B> as iter::adapters::zip::ZipImpl<A, B>>::next",
    "iter::adapters::zip::<iter::adapters::zip::Zip<A, B> as iter::adapters::zip::ZipImpl<A, B>>::nth",
    "iter::adapters::zip::<iter::adapters::zip::Zip<A, B> as iter::adapters::zip::ZipImpl<A, B>>::next_back",
    "iter::adapters::zip::<iter::adapters::zip::Zip<A, B> as iter::adapters::zip::SpecFold>::spec_fold",
    "iter::adapters::copied::<std::slice::Iter<'a, T> as iter::adapters::copied::SpecNextChunk<'a, N, T>>::spec_next_chunk",
    "iter::adapters::filter::Filter::<I, P>::next_chunk_dropless",
    "iter::adapters::filter_map::<iter::adapters::filter_map::FilterMap<I, F> as iter::Iterator>::next_chunk",
    "iter::adapters::array_chunks::ArrayChunks::<I, N>::next_back_remainder",
    "iter::adapters::array_chunks::<iter::adapters::array_chunks::ArrayChunks<I, N> as iter::adapters::array_chunks::SpecFold>::fold",
    "iter::adapters::map_windows::Buffer::<T, N>::as_array_ref",
    "iter::adapters::map_windows::Buffer::<T, N>::as_uninit_array_mut",
    "iter::adapters::map_windows::Buffer::<T, N>::push",
    "iter::adapters::map_windows::<iter::adapters::map_windows::Buffer<T, N> as std::ops::Drop>::drop",
    # Inner closures, drop guards, and helpers exercised by the above targets
    "iter::adapters::filter::next_chunk_dropless__closure_0",
    "iter::adapters::filter_map::next_chunk__closure_0",
    "iter::adapters::filter_map::<<iter::adapters::filter_map::FilterMap<I, F> as iter::Iterator>::next_chunk::Guard<'_, T> as std::ops::Drop>::drop",
    "iter::adapters::array_chunks::fold__closure_0",
    "iter::adapters::map_windows::Buffer::<T, N>::buffer_ptr",
    "iter::adapters::map_windows::Buffer::<T, N>::buffer_mut_ptr",
]
missing = [t for t in targets if f"Verifying function '{t}'" not in vf_out]
if missing:
    print(f"ERROR: Missing {len(missing)}/{len(targets)} Challenge 16 targets:", missing, file=sys.stderr)
    sys.exit(1)
print(f"OK: All 25/25 live Challenge 16 targets + 6 closures/guards/helpers ({len(targets)}/31) verified!")
PY
  fi

  echo "=== 6. Running refinement-checker (-C debug-assertions=$DBG) ==="
  "$REFINEMENT_CHECKER_BIN" --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs
done

if [ "${VF_UPDATE_FUNCTION_LIST:-0}" = "1" ]; then
  echo "verified-functions.txt was regenerated by this run, so this run did not check it. Run verify.sh again without VF_UPDATE_FUNCTION_LIST." >&2
  exit 3
fi

echo "=== CHALLENGE 16 VERIFICATION PASSED 100% (debug-assertions=on AND off) ==="
