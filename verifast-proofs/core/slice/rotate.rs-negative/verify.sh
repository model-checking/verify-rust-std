set -e -x

export VFVERSION=26.10

command -v verifast > /dev/null
command -v refinement-checker > /dev/null

tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
cp -a ../rotate.rs/original "$tmpdir/original"
cp -a ../rotate.rs/verified "$tmpdir/verified"

# Inject the single intended off-by-one mutation into the temporary verified copy.
awk '
  $0 == "        tmp = unsafe { ptr_replace__VeriFast_wrapper(x.add(i), tmp) };" {
    print "        tmp = unsafe { ptr_replace__VeriFast_wrapper(x.add(i + 1), tmp) };"
    hits++
    next
  }
  { print }
  END { if (hits != 1) exit 2 }
' ../rotate.rs/verified/rotate.rs > "$tmpdir/verified/rotate.rs"

vf_status=0
vf_out=$(verifast -rustc_args "--edition 2024" -allow_assume -allow_dead_code "$tmpdir/verified/lib.rs" 2>&1) || vf_status=$?
if [ "$vf_status" -ne 1 ]; then
  echo "$vf_out"
  echo "::error title=Unexpected VeriFast exit status::verifast exited $vf_status (expected 1) on verifast-proofs/core/slice/rotate.rs-negative"
  exit 1
fi
if ! grep -Fq "verified/rotate.rs" <<< "$vf_out" \
  || ! grep -Fq "No matching heap chunks" <<< "$vf_out" \
  || ! grep -Fq "ptr_rotate_gcd" <<< "$vf_out" \
  || ! grep -Fq "(i + 1)" <<< "$vf_out"; then
  echo "$vf_out"
  echo "::error title=Unexpected VeriFast diagnostic::verifast failed for an unexpected reason on rotate.rs-negative"
  exit 1
fi

rc_status=0
rc_out=$(refinement-checker --rustc-args "--edition 2024" "$tmpdir/original/lib.rs" "$tmpdir/verified/lib.rs" 2>&1) || rc_status=$?
if [ "$rc_status" -ne 1 ]; then
  echo "$rc_out"
  echo "::error title=Unexpected refinement-checker exit status::refinement-checker exited $rc_status (expected 1) on verifast-proofs/core/slice/rotate.rs-negative"
  exit 1
fi
if ! grep -Fq "In function rotate::ptr_rotate_gcd, cannot prove that" <<< "$rc_out"; then
  echo "$rc_out"
  echo "::error title=Unexpected refinement-checker diagnostic::refinement-checker failed for an unexpected reason on rotate.rs-negative"
  exit 1
fi

if ! diff ../../../../library/core/src/slice/rotate.rs ../rotate.rs/original/rotate.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
