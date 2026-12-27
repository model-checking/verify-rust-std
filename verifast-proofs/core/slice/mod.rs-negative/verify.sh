set -e -x

export VFVERSION=26.10

. ../../../setup-verifast-home
. ../mod.rs/build-deps.sh

command -v verifast > /dev/null
command -v refinement-checker > /dev/null

tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
build_slice_vf_deps "$tmpdir"
stage_slice_vf_crate ../mod.rs/original "$tmpdir/original"
stage_slice_vf_crate ../mod.rs/verified "$tmpdir/verified"

# Inject the single intended off-by-one mutation into the temporary verified copy.
awk '
  $0 == "            let mid = base + half;" {
    print "            let mid = base + half + 1;"
    hits++
    next
  }
  { print }
  END { if (hits != 1) exit 2 }
' ../mod.rs/verified/slice/mod.rs > "$tmpdir/verified/slice/mod.rs"

rustc_args="--edition=2024 --crate-type=lib --crate-name=slice_vf -Z force-unstable-if-unmarked --extern core=$tmpdir/libcore.rmeta --extern safety=$tmpdir/libsafety.so"

vf_status=0
vf_out=$(verifast -skip_specless_fns -allow_assume -rustc_args "$rustc_args" "$tmpdir/verified/lib.rs" 2>&1) || vf_status=$?
if [ "$vf_status" -ne 1 ]; then
  echo "$vf_out"
  echo "::error title=Unexpected VeriFast exit status::verifast exited $vf_status (expected 1) on verifast-proofs/core/slice/mod.rs-negative"
  exit 1
fi
if ! grep -Fq "verified/slice/mod.rs" <<< "$vf_out" \
  || ! grep -Fq "Cannot prove condition" <<< "$vf_out" \
  || ! grep -Fq "((base + /(size, 2)) + 1) < ptr_len(self)" <<< "$vf_out" \
  || ! grep -Fq "binary_search_by" <<< "$vf_out"; then
  echo "$vf_out"
  echo "::error title=Unexpected VeriFast diagnostic::verifast failed for an unexpected reason on mod.rs-negative"
  exit 1
fi

rc_status=0
rc_out=$(refinement-checker --rustc-args "$rustc_args" "$tmpdir/original/lib.rs" "$tmpdir/verified/lib.rs" 2>&1) || rc_status=$?
if [ "$rc_status" -ne 1 ]; then
  echo "$rc_out"
  echo "::error title=Unexpected refinement-checker exit status::refinement-checker exited $rc_status (expected 1) on verifast-proofs/core/slice/mod.rs-negative"
  exit 1
fi
if ! grep -Fq "fn slice::<impl [T]>::binary_search_by" <<< "$rc_out" \
  || ! grep -Fq "Command kinds do not match" <<< "$rc_out"; then
  echo "$rc_out"
  echo "::error title=Unexpected refinement-checker diagnostic::refinement-checker failed for an unexpected reason on mod.rs-negative"
  exit 1
fi

if ! diff ../../../../library/core/src/slice/mod.rs ../mod.rs/original/slice/mod.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
