set -e -x

export VFVERSION=26.10

verifast -rustc_args "--edition 2024" -allow_assume -allow_dead_code verified/lib.rs
refinement-checker --rustc-args "--edition 2024" original/lib.rs verified/lib.rs > /dev/null
if ! diff original/rotate.rs ../../../../library/core/src/slice/rotate.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
