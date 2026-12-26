set -e -x

export VFVERSION=26.10

if verifast -rustc_args "--edition 2021 --cfg test" -skip_specless_fns verified/lib.rs; then
  echo "::error title=VeriFast unexpectedly verified the negative proof::verifast exited 0 on verifast-proofs/alloc/collections/linked_list.rs-negative"
  exit 1
fi
if refinement-checker --rustc-args "--edition 2021 --cfg test" original/lib.rs verified/lib.rs; then
  echo "::error title=refinement-checker unexpectedly accepted the negative proof::refinement-checker exited 0 on verifast-proofs/alloc/collections/linked_list.rs-negative"
  exit 1
fi
if ! diff ../../../../library/alloc/src/collections/linked_list.rs original/linked_list.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi