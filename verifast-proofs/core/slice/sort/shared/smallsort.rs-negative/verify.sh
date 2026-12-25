#!/bin/bash

set -e -x

export VFVERSION=26.10

# Run positive controls + 20 VeriFast UB/functional mutants (Pass 1 & Pass 2, including the
# `[0, len_div_2]` two-step loop and trait impls) + 2 structural-pin tamper tests (including
# `mem::forget(gap_guard);` in `insert_tail`) + 2 refinement-checker tamper tests.
# Note: explicitly avoids the `#857` `set -e` + standalone `! verifast` trap by checking
# exit status AND diagnostic class inside `run_mutants.py`.
python3 run_mutants.py

# Ensure the positive proof's original/ copy stays byte-identical to upstream library/.
if ! diff ../smallsort.rs/original/slice/sort/shared/smallsort.rs ../../../../../../library/core/src/slice/sort/shared/smallsort.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
