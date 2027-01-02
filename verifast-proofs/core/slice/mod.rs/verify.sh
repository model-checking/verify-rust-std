set -e -x

export VFVERSION=26.10

. ../../../setup-verifast-home
. ./build-deps.sh

tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
build_slice_vf_deps "$tmpdir"
stage_slice_vf_crate original "$tmpdir/original"
stage_slice_vf_crate verified "$tmpdir/verified"

rustc_args="--edition=2024 --crate-type=lib --crate-name=slice_vf -Z force-unstable-if-unmarked --extern core=$tmpdir/libcore.rmeta --extern safety=$tmpdir/libsafety.so"

vf_out=$(verifast -skip_specless_fns -allow_assume -verbose 1 -rustc_args "$rustc_args" "$tmpdir/verified/lib.rs" 2>&1)
grep -Fq "Verifying function 'slice::<impl [T]>::binary_search_by'" <<< "$vf_out"
grep -Fq "Verifying function 'slice::<impl [T]>::rotate_left'" <<< "$vf_out"
grep -Fq "Verifying function 'slice::<impl [T]>::rotate_right'" <<< "$vf_out"
grep -Fq "Verifying function 'slice::<impl [T]>::swap_with_slice'" <<< "$vf_out"
grep -Fq "Verifying function 'slice::<impl [T]>::len'" <<< "$vf_out"
grep -Fq "Verifying function 'slice::<impl [T]>::as_mut_ptr'" <<< "$vf_out"
grep -Fq "0 errors found" <<< "$vf_out"

refinement-checker --rustc-args "$rustc_args" "$tmpdir/original/lib.rs" "$tmpdir/verified/lib.rs" > /dev/null

if ! diff original/slice/mod.rs ../../../../library/core/src/slice/mod.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
