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
const_param = re.compile(r"\bconst\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([^,>=;(){}]+?)\s*[,>]")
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
EXPECTED_LEMMAS = 71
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
# (std_extra.rsspec). VeriFast cannot check that. Each call must have the argument `&x`, and the function that
# contains the call must bind `x` with exactly one `let x`, with no `let mut x` or `mut x:`, and must not take a raw
# pointer to `x`.
FN_START = r"(?m)^[ \t]*(?:pub(?:\([^)]*\))?[ \t]+)?(?:const[ \t]+)?(?:unsafe[ \t]+)?fn[ \t]+\w+"
def immut_local_problems(text):
    problems = []
    starts = [m.start() for m in re.finditer(FN_START, text)]
    for m in re.finditer(r"\b(immut_local_ref_initialized_\w+)\s*\(([^()]*)\)", text):
        arg = re.fullmatch(r"\s*&([A-Za-z_][A-Za-z0-9_]*)\s*", m.group(2))
        before = [i for i in starts if i < m.start()]
        if not arg or not before:
            problems.append(f"{m.group(0)}: the argument is not `&x` inside a function")
            continue
        x = arg.group(1)
        after = [i for i in starts if i > m.start()]
        body = text[before[-1]:(after[0] if after else len(text))]
        lets = len(re.findall(r"\blet[ \t]+" + x + r"\b", body))
        muts = len(re.findall(r"\bmut[ \t]+" + x + r"\b", body))
        raws = len(re.findall(r"&[ \t]*raw[ \t]+(?:const|mut)[ \t]+" + x + r"\b|addr_of(?:_mut)?!\s*\(\s*" + x + r"\b", body))
        if lets != 1 or muts != 0 or raws != 0:
            problems.append(f"{m.group(0)}: `{x}` must be bound by one `let {x}` without `mut`, with no raw pointer to it "
                            f"(found {lets} `let {x}`, {muts} `mut {x}`, {raws} raw pointers)")
    return problems
_ok = "fn f() {\n    let b = g();\n    //@ std::immut_local_ref_initialized_Range_usize(&b);\n    h(&b)\n}\n"
assert immut_local_problems(_ok) == []
assert len(immut_local_problems(_ok.replace("let b", "let mut b"))) == 1
assert len(immut_local_problems(_ok.replace("fn f() {", "fn f(mut b: R) {").replace("    let b = g();\n", ""))) == 1
assert len(immut_local_problems(_ok.replace("(&b);", "(p);"))) == 1
assert len(immut_local_problems(_ok.replace("h(&b)", "let p = &raw const b; h(&b)"))) == 1
assert len(immut_local_problems(_ok + "fn g2() {\n    //@ std::immut_local_ref_initialized_Range_usize(&b);\n}\n")) == 1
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
  # debug-assertions=on run; the debug-assertions=off run is then compared with it).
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

echo "Challenge 17 (core::slice): ALL 37/37 targets + 6 rotate.rs functions + 10 GetDisjointMutIndex impl methods verified and refinement-checked (debug-assertions=on and off)."
