#!/usr/bin/env bash
# Verification script for Challenge 18 (core::slice::iter).
# Scope and limits of what this script establishes: see README.md and TRUSTED-BASE.md (Section 6).
# Checks:
#   1. Byte-identity of original/slice/iter.rs and original/slice/iter/macros.rs vs library/core/src/slice/
#   2. No forbidden directive and no VeriFast assume(...) anywhere in verified/; no bodyless lemma in verified/**/*.rs
#      (the bodyless, trusted lemmas are in verified/std_extra.rsspec, which this check does not cover)
#   2b. Every lemma declaration in verified/**/*.rs is parsed and needs a body; the type_pred_def / type_proj_def
#      set is compared with the expected (empty) list
#   2c. Normal form of verified/, SHA-256 pins of the trusted files, word counts and line pins
#   3. The patched VeriFast 26.10 toolchain and the sysroot are built (or found already built)
#   4. VeriFast (WITHOUT -allow_assume, WITHOUT -allow_dead_code, WITHOUT -allow_ignore_ref_creation) under BOTH -C debug-assertions=on AND -C debug-assertions=off
#   5. Target check: 96 function names appear as verified in the VeriFast -verbose 1 output. Of these, 82 are
#      functions the challenge lists and are verified as listed, 1 is IterMut::make_slice (listed as a safe fn,
#      verified here as an unsafe fn), and 13 are not listed by the challenge (8 unsafe helpers of iterator!,
#      GenericSplitN::{next, size_hint}, ArrayWindows::__iterator_get_unchecked, Iter::as_slice, IterMut::as_slice).
#      The challenge lists 85 functions; ArrayChunks and ArrayChunksMut (2 rows) do not exist in this snapshot.
#   6. refinement-checker under BOTH -C debug-assertions=on AND -C debug-assertions=off
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"
cd "$SCRIPT_DIR"

echo "=== 1. Checking byte-identity against library/core/src/slice/ ==="
if ! diff -u "$REPO_ROOT/library/core/src/slice/iter.rs" original/slice/iter.rs; then
  echo "ERROR: original/slice/iter.rs differs from library/core/src/slice/iter.rs!" >&2
  exit 1
fi
if ! diff -u "$REPO_ROOT/library/core/src/slice/iter/macros.rs" original/slice/iter/macros.rs; then
  echo "ERROR: original/slice/iter/macros.rs differs from library/core/src/slice/iter/macros.rs!" >&2
  exit 1
fi
echo "OK: original/slice/iter.rs and original/slice/iter/macros.rs are byte-identical to library/core/src/slice/."

echo "=== 2. Checking for forbidden directives and assume(...) in verified/, and for bodyless lemmas in verified/**/*.rs ==="
if grep -rnE 'assume_correct|__VeriFast_wrapper|#\[verifast::trusted\]|ignore_ref_creation|allow_ignore_ref_creation|allow_assume|allow_dead_code|trusted_safe_trait_contract' verified/; then
  echo "ERROR: Forbidden directive found in verified/!" >&2
  exit 1
fi
if grep -rn '\bassume(' verified/ | grep -v 'kani::assume('; then
  echo "ERROR: VeriFast assume(...) found in verified/!" >&2
  exit 1
fi
# 2b. Every lemma in verified/**/*.rs has a body, and the type_pred_def/type_proj_def set is the expected one.
python3 - <<'PY'
EXPECTED_LEMMAS = 148
EXPECTED_TYPE_DEFS = []
EXPECTED_CALLS = {}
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
if calls != EXPECTED_CALLS:
    for name in EXPECTED_CALLS:
        if calls[name] != EXPECTED_CALLS[name]:
            print(f"ERROR: {calls[name]} calls of the trusted lemma {name} in verified/**/*.rs, expected {EXPECTED_CALLS[name]}", file=sys.stderr)
    sys.exit(1)
if total != EXPECTED_LEMMAS:
    print(f"ERROR: found {total} lemmas in verified/**/*.rs, expected {EXPECTED_LEMMAS}; update this number together with the documents", file=sys.stderr)
    sys.exit(1)
print(f"OK: all {total} lemmas in verified/**/*.rs have a body; {len(type_defs)} type_pred_def/type_proj_def, all in the expected list; " + (f"calls of side-conditioned trusted lemmas as counted: {calls}" if EXPECTED_CALLS else "no trusted lemma of std_extra.rsspec has a side condition that this step counts") + " (std_extra.rsspec is trusted and not covered).")
PY
echo "OK: No forbidden directive and no assume(...) in verified/."

# 2c. Normal form of verified/ and pins. Steps 2 and 2b read the sources as text. This step rejects every text that
#     VeriFast could read differently from them, pins the trusted files by hash, and counts, over the whole text
#     (comments included), the words that TRUSTED-BASE.md gives numbers for. Every rule fails closed.
(cd "$SCRIPT_DIR" && python3 -I - <<'PY'
PINNED_SHA256 = {
    "verified/std_extra.rsspec":
        "f1bba5df64cf6b0b2d2f6489d215419866491bb446effecb9299e8decfab1190",
    "trusted-safe-trait-contracts.txt":
        "d512352cfa6bbf3911de002e471a146a6eb6fde30b80a7c6e961a8e0d2eb1b53",
}
OTHER_FILES = {"verified/std_extra.rsspec"}  # the only file under verified/ that is not a .rs file
WORD_COUNTS = {
    "lem": 148,
    "lem_auto": 0,
    "type_pred_def": 0,
    "type_proj_def": 0,
    "allow_dead_code": 0,
    "leak": 220,
}
# Definitions of the form `pred<..> <Type>.name(..) = ..;` (instances of a type predicate), by name.
# SHA-256 of the sorted lines (leading and trailing spaces removed) that contain each word.
LINE_SHA256 = {
    "type_pred_def": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "type_proj_def": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "allow_dead_code": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "leak": "0ccdae1396ee35689b3f6f825e6d9dcb4175746539908ec7597d2f32d5680d9b",
}
# SHA-256 of the items (see below) in which each trusted lemma with a side condition occurs.
ITEM_SHA256 = {
}
TYPE_PRED_INSTANCES = {"own": 20, "share": 15, "size_hint_post": 11}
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
VF_CH18_HOME="${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch18}"
bash "$SCRIPT_DIR/verifast-patches/build.sh" "$VF_CH18_HOME"
VERIFAST_BIN="$VF_CH18_HOME/bin/verifast"
REFINEMENT_CHECKER_BIN="$VF_CH18_HOME/bin/refinement-checker"
export PATH="$VF_CH18_HOME/bin:$PATH"
export LD_LIBRARY_PATH="$VF_CH18_HOME/bin${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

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
SYSROOT_DIR="${VF_SYSROOT_DIR:-$REPO_ROOT/library/target/vf_sysroot_iter}"
SYSROOT_LIB="$SYSROOT_DIR/lib/rustlib/$HOST_TRIPLE/lib"
bash "$SCRIPT_DIR/build-sysroot.sh"

BASE_RUSTC_ARGS="--crate-type lib --edition=2024 --extern core=$SYSROOT_LIB/libcore_noiter.rlib --extern safety=$SYSROOT_LIB/libsafety.so -L dependency=$SYSROOT_LIB -Z force-unstable-if-unmarked -A warnings"

TMPLOG="$(mktemp)"
trap 'rm -f "$TMPLOG"' EXIT

for DBG in on off; do
  RUSTC_ARGS="$BASE_RUSTC_ARGS -C debug-assertions=$DBG"
  echo "=== 4. Running VeriFast (WITHOUT -allow_assume / -allow_ignore_ref_creation, -C debug-assertions=$DBG) ==="
  "$VERIFAST_BIN" -verbose 1 -rustc_args "$RUSTC_ARGS" -extern_spec "std=verified/std_extra.rsspec" -skip_specless_fns -ignore_unwind_paths "${TRUSTED_TRAIT_CONTRACT_ARGS[@]}" verified/lib.rs > "$TMPLOG" 2>&1 || {
    if grep -q "error:" "$TMPLOG"; then
      grep -n -C 4 "error:" "$TMPLOG" | head -n 40 >&2
    else
      tail -n 40 "$TMPLOG" >&2
    fi
    exit 1
  }
  if ! grep -q "0 errors found" "$TMPLOG"; then
    echo "ERROR: VeriFast did not report '0 errors found' (debug-assertions=$DBG)!" >&2
    tail -n 40 "$TMPLOG" >&2
    exit 1
  fi
  tail -n 2 "$TMPLOG"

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
    echo "=== 5. Checking that 96 functions (83 listed by Challenge 18, 13 not listed) appear as verified in the VeriFast -verbose 1 log ==="
    python3 - "$TMPLOG" <<'PY'
import sys
vf_out = open(sys.argv[1]).read()
targets = [
    # Part 1: iterator! for Iter (16 listed safe fns + 4 unlisted unsafe helpers = 20)
    "slice::iter::Iter::<'a, T>::make_slice",
    "slice::iter::<slice::iter::Iter<'_, T> as iter::ExactSizeIterator>::len",
    "slice::iter::<slice::iter::Iter<'_, T> as iter::ExactSizeIterator>::is_empty",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::next",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::size_hint",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::count",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::nth",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::advance_by",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::last",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::fold",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::for_each",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::position",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::rposition",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::DoubleEndedIterator>::nth_back",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::DoubleEndedIterator>::advance_back_by",
    "slice::iter::Iter::<'a, T>::next_back_unchecked",
    "slice::iter::Iter::<'a, T>::post_inc_start",
    "slice::iter::Iter::<'a, T>::pre_dec_end",
    "slice::iter::<slice::iter::Iter<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    # Part 1: iterator! for IterMut (15 listed safe fns + make_slice, listed as safe but verified as unsafe fn,
    # + 4 unlisted unsafe helpers = 20)
    "slice::iter::IterMut::<'a, T>::make_slice",
    "slice::iter::<slice::iter::IterMut<'_, T> as iter::ExactSizeIterator>::len",
    "slice::iter::<slice::iter::IterMut<'_, T> as iter::ExactSizeIterator>::is_empty",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::next",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::size_hint",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::count",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::nth",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::advance_by",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::last",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::fold",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::for_each",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::position",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::rposition",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::DoubleEndedIterator>::nth_back",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::DoubleEndedIterator>::advance_back_by",
    "slice::iter::IterMut::<'a, T>::next_back_unchecked",
    "slice::iter::IterMut::<'a, T>::post_inc_start",
    "slice::iter::IterMut::<'a, T>::pre_dec_end",
    "slice::iter::<slice::iter::IterMut<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    # Part 1: forward_iterator! (4 types x 2 methods = 8, listed) + GenericSplitN (2, not listed)
    "slice::iter::<slice::iter::SplitN<'a, T, P> as iter::Iterator>::next",
    "slice::iter::<slice::iter::SplitN<'a, T, P> as iter::Iterator>::size_hint",
    "slice::iter::<slice::iter::RSplitN<'a, T, P> as iter::Iterator>::next",
    "slice::iter::<slice::iter::RSplitN<'a, T, P> as iter::Iterator>::size_hint",
    "slice::iter::<slice::iter::SplitNMut<'a, T, P> as iter::Iterator>::next",
    "slice::iter::<slice::iter::SplitNMut<'a, T, P> as iter::Iterator>::size_hint",
    "slice::iter::<slice::iter::RSplitNMut<'a, T, P> as iter::Iterator>::next",
    "slice::iter::<slice::iter::RSplitNMut<'a, T, P> as iter::Iterator>::size_hint",
    "slice::iter::<slice::iter::GenericSplitN<I> as iter::Iterator>::next",
    "slice::iter::<slice::iter::GenericSplitN<I> as iter::Iterator>::size_hint",
    # Part 2A: 10 unsafe __iterator_get_unchecked contracts (9 listed rows + ArrayWindows, not listed)
    "slice::iter::<slice::iter::Windows<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::Chunks<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::ChunksMut<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::ChunksExact<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::ChunksExactMut<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::ArrayWindows<'a, T, N> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::RChunks<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::RChunksMut<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::RChunksExact<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    "slice::iter::<slice::iter::RChunksExactMut<'a, T> as iter::Iterator>::__iterator_get_unchecked",
    # Part 2B: 34 listed safe abstractions + Iter::as_slice and IterMut::as_slice (not listed) = 36 names
    "slice::iter::Iter::<'a, T>::new",
    "slice::iter::Iter::<'a, T>::as_slice",
    "slice::iter::IterMut::<'a, T>::new",
    "slice::iter::IterMut::<'a, T>::into_slice",
    "slice::iter::IterMut::<'a, T>::as_slice",
    "slice::iter::IterMut::<'a, T>::as_mut_slice",
    "slice::iter::<slice::iter::Split<'a, T, P> as iter::Iterator>::next",
    "slice::iter::<slice::iter::Split<'a, T, P> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::Chunks<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::ChunksMut<'a, T> as iter::Iterator>::next",
    "slice::iter::<slice::iter::ChunksMut<'a, T> as iter::Iterator>::nth",
    "slice::iter::<slice::iter::ChunksMut<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::ChunksMut<'a, T> as iter::DoubleEndedIterator>::nth_back",
    "slice::iter::ChunksExact::<'a, T>::new",
    "slice::iter::ChunksExactMut::<'a, T>::new",
    "slice::iter::<slice::iter::ChunksExactMut<'a, T> as iter::Iterator>::next",
    "slice::iter::<slice::iter::ChunksExactMut<'a, T> as iter::Iterator>::nth",
    "slice::iter::<slice::iter::ChunksExactMut<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::ChunksExactMut<'a, T> as iter::DoubleEndedIterator>::nth_back",
    "slice::iter::<slice::iter::ArrayWindows<'a, T, N> as iter::Iterator>::next",
    "slice::iter::<slice::iter::ArrayWindows<'a, T, N> as iter::Iterator>::nth",
    "slice::iter::<slice::iter::ArrayWindows<'a, T, N> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::ArrayWindows<'a, T, N> as iter::DoubleEndedIterator>::nth_back",
    "slice::iter::<slice::iter::RChunks<'a, T> as iter::Iterator>::next",
    "slice::iter::<slice::iter::RChunks<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::RChunksMut<'a, T> as iter::Iterator>::next",
    "slice::iter::<slice::iter::RChunksMut<'a, T> as iter::Iterator>::nth",
    "slice::iter::<slice::iter::RChunksMut<'a, T> as iter::Iterator>::last",
    "slice::iter::<slice::iter::RChunksMut<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::RChunksMut<'a, T> as iter::DoubleEndedIterator>::nth_back",
    "slice::iter::RChunksExact::<'a, T>::new",
    "slice::iter::RChunksExactMut::<'a, T>::new",
    "slice::iter::<slice::iter::RChunksExactMut<'a, T> as iter::Iterator>::next",
    "slice::iter::<slice::iter::RChunksExactMut<'a, T> as iter::Iterator>::nth",
    "slice::iter::<slice::iter::RChunksExactMut<'a, T> as iter::DoubleEndedIterator>::next_back",
    "slice::iter::<slice::iter::RChunksExactMut<'a, T> as iter::DoubleEndedIterator>::nth_back",
]
missing = [t for t in targets if f"Verifying function '{t}'" not in vf_out]
if missing:
    print(f"ERROR: Missing {len(missing)}/{len(targets)} expected functions:", missing, file=sys.stderr)
    sys.exit(1)
print(f"OK: {len(targets)}/{len(targets)} expected functions appear as verified in the log (83 listed by Challenge 18, 13 not listed).")
PY
  fi

  echo "=== 6. Running refinement-checker (-C debug-assertions=$DBG) ==="
  "$REFINEMENT_CHECKER_BIN" --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs
done

if [ "${VF_UPDATE_FUNCTION_LIST:-0}" = "1" ]; then
  echo "verified-functions.txt was regenerated by this run, so this run did not check it. Run verify.sh again without VF_UPDATE_FUNCTION_LIST." >&2
  exit 3
fi

echo "=== Challenge 18: VeriFast and refinement-checker passed (debug-assertions=on and off). Scope and caveats: TRUSTED-BASE.md ==="
