#!/usr/bin/env bash
# Complete verification script for Challenge 16 (core::iter::adapters).
# Verifies:
#   1. Byte-identity of all 13 original/iter/adapters/*.rs files vs library/core/src/iter/adapters/
#   2. Zero assume_correct, zero __VeriFast_wrapper, zero #[verifast::trusted], zero ignore_ref_creation,
#      zero assume(...), and zero bodyless lemmas in verified/**/*.rs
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
# that. Each call must have the address argument `&x`, and the nearest binding of `x` before the call (`let x`, or a
# closure parameter `|x|`) must be without `mut`, with no raw pointer to `x` between the binding and the call.
def immut_local_problems(text):
    problems = []
    for m in re.finditer(r"\bimmut_local_share\b(?:::<.*>)?\s*\(([^()]*)\)", text):
        arg = re.fullmatch(r"\s*&([A-Za-z_][A-Za-z0-9_]*)\s*", m.group(1).split(",")[-1])
        if not arg:
            problems.append(f"{m.group(0)}: the last argument is not `&x`")
            continue
        x = arg.group(1)
        binds = list(re.finditer(r"\blet\s+(mut\s+)?" + x + r"\b|\|\s*(mut\s+)?" + x + r"\s*[|,:]", text[:m.start()]))
        if not binds:
            problems.append(f"{m.group(0)}: no binding of `{x}` before the call")
            continue
        b = binds[-1]
        raws = re.findall(r"&\s*raw\s+(?:const|mut)\s+" + x + r"\b|addr_of(?:_mut)?!\s*\(\s*" + x + r"\b", text[b.start():m.start()])
        if b.group(1) or b.group(2) or raws:
            problems.append(f"{m.group(0)}: `{x}` is bound with `mut`, or a raw pointer to it is taken")
    return problems
_ok = "f(|element| {\n    //@ std::iter::immut_local_share::< <I as iter::Iterator>::Item>(k, t, &element);\n})"
assert immut_local_problems(_ok) == []
assert len(immut_local_problems(_ok.replace("|element|", "|mut element|"))) == 1
assert len(immut_local_problems(_ok.replace("|element|", "|other|"))) == 1
assert len(immut_local_problems(_ok.replace("&element)", "p)"))) == 1
assert len(immut_local_problems(_ok.replace("{\n", "{\n    let p = &raw const element;\n", 1))) == 1
assert immut_local_problems("let x = 1;\n//@ std::iter::immut_local_share::<u8>(k, t, &x);") == []
assert len(immut_local_problems("let mut x = 1;\n//@ std::iter::immut_local_share::<u8>(k, t, &x);")) == 1
checked_immut = 0
for path in sorted(glob.glob("verified/**/*.rs", recursive=True)):
    text = open(path).read()
    checked_immut += len(re.findall(r"\bimmut_local_share\b", text))
    for problem in immut_local_problems(text):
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
  # debug-assertions=on run; the debug-assertions=off run is then compared with it).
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

echo "=== CHALLENGE 16 VERIFICATION PASSED 100% (debug-assertions=on AND off) ==="
