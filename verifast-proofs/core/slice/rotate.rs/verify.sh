set -e -x

export VFVERSION=26.10

verifast -skip_specless_fns -ignore_unwind_paths -allow_assume -extern_spec rotate_axioms=verified/rotate_axioms.rsspec verified/lib.rs
verifast -rustc_args '--cfg feature="optimize_for_size"' -skip_specless_fns -ignore_unwind_paths -allow_assume -allow_dead_code -extern_spec rotate_axioms=verified/rotate_axioms.rsspec verified/lib.rs
refinement-checker original/lib.rs verified/lib.rs > /dev/null
refinement-checker --rustc-args '--cfg feature="optimize_for_size"' original/lib.rs verified/lib.rs > /dev/null
if ! diff original/rotate.rs ../../../../library/core/src/slice/rotate.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
