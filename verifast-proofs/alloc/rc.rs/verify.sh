set -e

# Proof of five unsafe functions of alloc::rc (Challenge 26): Rc::from_raw, Rc::from_raw_in, Weak::from_raw, Weak::from_raw_in
# and Rc::get_mut_unchecked, with the private functions they call. See README.md for what the contracts say and do not say.
# It needs the VeriFast that README.md names, which is not a release, so it is not yet called from check-verifast-proofs.sh.
# Put the `bin` directory of that VeriFast on the PATH, and the `bin` directory of the toolchain before any other `rustc`:
#
#   export PATH=<verifast>/bin:$HOME/.rustup/toolchains/nightly-2026-09-25-<host>/bin:$PATH
#   bash verify.sh

export RUSTUP_TOOLCHAIN=${RUSTUP_TOOLCHAIN:-nightly-2026-09-25}
VFTARGET=${VFTARGET:-aarch64-unknown-linux-gnu}

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

CHECK_PROOF=../../check-proof.sh
CHECK_PROOF_SHA256=d52fb454455f43c2bb92102bf0bf079769e7edd9d543a7478c280054ff9d2d83
[ "$( (sha256sum "$CHECK_PROOF" 2>/dev/null || shasum -a 256 "$CHECK_PROOF") | awk '{ print $1 }')" = "$CHECK_PROOF_SHA256" ] || stop "verifast-proofs/check-proof.sh is not the version that this proof pins."
sh "$CHECK_PROOF" . || stop "The shared checks failed."
exec 3>&1
verifast() { sh "$CHECK_PROOF" vf-args "$@" >&3 2>&1 || { echo "::error::VeriFast would read a file that the shared checks do not read." >&3; exit 1; }; command verifast "$@"; }

# Every function below has to be among those VeriFast says it verifies: -skip_specless_fns skips a function without a contract.
FUNCTIONS="rc::Rc::<T>::from_raw
rc::Rc::<T, A>::from_raw_in
rc::Rc::<T, A>::get_mut_unchecked
rc::Weak::<T>::from_raw
rc::Weak::<T, A>::from_raw_in
rc::Rc::<T, A>::from_inner_in
rc::Rc::<T, A>::from_ptr_in
rc::is_dangling
rc::data_offset
rc::data_offset_alignment
rc::inner_of_value_is_inverse"

OUT=$TMP/out
for DEBUG in on off; do
  STATEMENTS=175
  # Paths after a panic are checked (no -ignore_unwind_paths): each contract says the function does not panic.
  RUSTC_ARGS="--edition 2021 -C panic=unwind -C debug-assertions=$DEBUG --target $VFTARGET"
  verifast -verbose 1 -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_dead_code verified/lib.rs > "$OUT" 2>&1 || { tail -n 20 "$OUT"; stop "VeriFast refuses (debug assertions $DEBUG)."; }
  grep -q "^0 errors found ($STATEMENTS statements verified)" "$OUT" || stop "Not 0 errors and $STATEMENTS statements (debug assertions $DEBUG)."
  while IFS= read -r FN; do
    grep -qF "Verifying function '$FN'" "$OUT" || stop "Not verified (debug assertions $DEBUG): $FN"
  done <<< "$FUNCTIONS"
  echo "debug assertions $DEBUG: $(grep '^0 errors found' "$OUT")"
done
echo "ALL CHECKS PASSED"
