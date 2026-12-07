#!/bin/bash
set -e -x

export VFVERSION=26.10

# Guardrail 1: Mechanical `assume(` whitelist & `assume(false)` ban.
# Only the 4 strict-weak-order axioms in sort_theory.rs, Rust's own
# `intrinsics::assume(len_div_2 != 0)` (whose precondition is proved), and
# `unsafe fn assume(b: bool);` in std_extra.rsspec may contain `assume(`.
python3 - <<'PYEOF'
import pathlib, re, sys

allowed = {
    "sort_theory.rs": [
        "assume(is_swo::<T>(sw_lt::<T, F>(f)) == true);",
        "assume(lt_of(lt, x, x) == false);",
        "assume(lt_of(lt, x, z) == true);",
        "assume(lt_of(lt, x, z) == false);",
    ],
    "std_extra.rsspec": [
        "unsafe fn assume(b: bool);",
    ],
    "verified/default_impls/smallsort.rs": [
        "intrinsics::assume(len_div_2 != 0); // This can avoid useless code-gen.",
    ],
    "verified/specialized_impls/smallsort.rs": [
        "intrinsics::assume(len_div_2 != 0); // This can avoid useless code-gen.",
    ],
}

files = [
    "sort_theory.rs",
    "std_extra.rsspec",
    "verified/default_impls/lib.rs",
    "verified/default_impls/smallsort.rs",
    "verified/specialized_impls/lib.rs",
    "verified/specialized_impls/smallsort.rs",
]

assume_pat = re.compile(r"\bassume\s*\(")
assume_false_pat = re.compile(r"\bassume\s*\(\s*false\s*\)")

for rel in files:
    text = pathlib.Path(rel).read_text()
    if assume_false_pat.search(text):
        sys.exit(f"ERROR: forbidden assume(false) in {rel}")
    found = [line.strip() for line in text.splitlines() if assume_pat.search(line)]
    exp = allowed.get(rel, [])
    if found != exp:
        sys.exit(f"ERROR: unexpected assume( occurrences in {rel}:\n  found:    {found}\n  expected: {exp}")
print("OK: assume( whitelist verified (4 SWO axioms + Rust intrinsics::assume only; 0 assume(false))")
PYEOF

# Guardrail 2: Mechanically verify that the closed-world freeze-dispatch wrapper
# contracts in verified/specialized_impls/smallsort.rs are textually identical
# (modulo indentation) to BOTH independently verified impls of
# `UnstableSmallSortFreezeTypeImpl` (default + specialized CopyMarker).
python3 - <<'PYEOF'
import pathlib, re, sys

def extract_spec(path: str, block_anchor: str, fn_anchor: str) -> str:
    text = pathlib.Path(path).read_text()
    b_idx = text.find(block_anchor)
    if b_idx < 0:
        sys.exit(f"ERROR: block anchor not found in {path}: {block_anchor!r}")
    idx = text.find(fn_anchor, b_idx)
    if idx < 0:
        sys.exit(f"ERROR: fn anchor not found in {path} after {block_anchor!r}: {fn_anchor!r}")
    tail = text[idx + len(fn_anchor):]
    # Collect contract lines up to `//@ assume_correct`, `safety_proof`, or `{`
    lines = []
    in_block = False
    for line in tail.splitlines():
        s = line.strip()
        if s.startswith("//@ assume_correct") or s.startswith("safety_proof") or s == "{":
            break
        if s == "/*@":
            in_block = True
            continue
        if in_block:
            if s == "@*/":
                in_block = False
                continue
            if s == "safety_proof {":
                break
            lines.append(s)
        elif s.startswith("//@"):
            lines.append(s[3:].strip())
    spec = "\n".join(l for l in lines if l)
    if not spec:
        sys.exit(f"ERROR: empty spec extracted for {fn_anchor!r} in {path}")
    return spec

def_path = "verified/default_impls/smallsort.rs"
spec_path = "verified/specialized_impls/smallsort.rs"

# 1. `small_sort_threshold` contract equality across wrapper, default impl, specialized impl
w_thr = extract_spec(
    spec_path,
    "unsafe fn call_unstable_freeze_small_sort_threshold__VeriFast_wrapper",
    "unsafe fn call_unstable_freeze_small_sort_threshold__VeriFast_wrapper<T: FreezeMarker>() -> usize",
)
d_thr = extract_spec(
    def_path,
    "impl<T: FreezeMarker> UnstableSmallSortFreezeTypeImpl for T {",
    "default fn small_sort_threshold() -> usize",
)
s_thr = extract_spec(
    spec_path,
    "impl<T: FreezeMarker + CopyMarker> UnstableSmallSortFreezeTypeImpl for T {",
    "fn small_sort_threshold() -> usize",
)
if not (w_thr == d_thr == s_thr):
    sys.exit(
        f"ERROR: small_sort_threshold spec mismatch!\n"
        f"--- wrapper ---\n{w_thr}\n--- default ---\n{d_thr}\n--- specialized ---\n{s_thr}"
    )

# 2. `small_sort` contract equality across wrapper, default impl, specialized impl
w_sort = extract_spec(
    spec_path,
    "unsafe fn call_unstable_freeze_small_sort__VeriFast_wrapper",
    "unsafe fn call_unstable_freeze_small_sort__VeriFast_wrapper<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(\n    v: &mut [T],\n    is_less: &mut F,\n)",
)
d_sort = extract_spec(
    def_path,
    "impl<T: FreezeMarker> UnstableSmallSortFreezeTypeImpl for T {",
    "default fn small_sort<F>(v: &mut [T], is_less: &mut F)\n    where\n        F: FnMut(&T, &T) -> bool,",
)
s_sort = extract_spec(
    spec_path,
    "impl<T: FreezeMarker + CopyMarker> UnstableSmallSortFreezeTypeImpl for T {",
    "fn small_sort<F>(v: &mut [T], is_less: &mut F)\n    where\n        F: FnMut(&T, &T) -> bool,",
)

if not (w_sort == d_sort == s_sort):
    sys.exit(
        f"ERROR: small_sort spec mismatch!\n"
        f"--- wrapper ---\n{w_sort}\n--- default ---\n{d_sort}\n--- specialized ---\n{s_sort}"
    )
print("OK: freeze-dispatch wrapper specs match BOTH verified UnstableSmallSortFreezeTypeImpl impls identically")
PYEOF

# 1. Verify all helper functions and the 3 default trait impls (arbitrary slice length,
#    memory safety + permutation/sortedness contracts, zero -ignore_ref_creation).
verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume \
  -extern_spec std=std_extra.rsspec verified/default_impls/lib.rs

# 2. Verify all helper functions and the 3 specialized trait impls (FreezeMarker / CopyMarker).
verifast -rustc_args "--edition 2024" -skip_specless_fns -ignore_unwind_paths -allow_assume \
  -extern_spec std=std_extra.rsspec verified/specialized_impls/lib.rs

# 3. Refinement check: with-directives refines both verified crates.
refinement-checker --rustc-args "--edition 2024" with-directives/lib.rs verified/default_impls/lib.rs > /dev/null
refinement-checker --rustc-args "--edition 2024" with-directives/lib.rs verified/specialized_impls/lib.rs > /dev/null

# 4. Audit with-directives/smallsort.rs against original/smallsort.rs via exact pinned patch.
TMP_PATCH="$(mktemp)"
trap 'rm -f "$TMP_PATCH"' EXIT
DIFF_RC=0
diff -u --label original/smallsort.rs --label with-directives/smallsort.rs \
  original/smallsort.rs with-directives/smallsort.rs > "$TMP_PATCH" || DIFF_RC=$?
test "$DIFF_RC" -eq 1
diff -u "$TMP_PATCH" with-directives.patch

# 5. Ensure original/smallsort.rs matches library/core/src/slice/sort/shared/smallsort.rs byte-for-byte.
if ! diff original/smallsort.rs ../../../../../../library/core/src/slice/sort/shared/smallsort.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
