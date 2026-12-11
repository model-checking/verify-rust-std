set -e -x

export VFVERSION=26.10

# This proof needs VeriFast fixes that are not yet in a released VeriFast (see README.md), so it is not yet
# called from check-verifast-proofs.sh.
#
# The AtomicI128/AtomicU128::from_ptr proofs need a target with 128-bit atomics. On an x86_64 host, run with
#   VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
# after `rustup target add aarch64-unknown-linux-gnu` for the VeriFast Rust toolchain.
TARGET_ARGS=${VFTARGET:+ --target $VFTARGET}

OUT=$(mktemp)
trap 'rm -f "$OUT"' EXIT

verifast -rustc_args "--edition 2021$TARGET_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume verified/lib.rs > "$OUT" 2>&1 || { cat "$OUT"; false; }
# A function that loses its contract is skipped without a message, but then fewer statements are verified. If the proof
# changes, update this number and the one in README.md.
grep '^0 errors found (686 statements verified)' "$OUT" || { cat "$OUT"; false; }
refinement-checker --rustc-args "--edition 2021$TARGET_ARGS" original/lib.rs verified/lib.rs > /dev/null

# original/sync/atomic.rs is library/core/src/sync/atomic.rs except for 4 rustc_diagnostic_item attribute lines,
# which become doc attributes (README.md, P1). Check that nothing else differs.
LIB=../../../../library/core/src/sync
CHANGED=$(diff original/sync/atomic.rs $LIB/atomic.rs | grep -c '^[<>]' || true)
PREP=$(diff original/sync/atomic.rs $LIB/atomic.rs | grep '^[<>]' | grep -c 'rustc_diagnostic_item' || true)
if [ "$CHANGED" != 8 ] || [ "$PREP" != 8 ]; then
  echo "::error title=Please update verifast-proofs/core/sync/atomic.rs::original/sync/atomic.rs differs from library/core/src/sync/atomic.rs in more than the 4 prepared attribute lines."
  false
fi
diff original/sync/atomic_load_volatile.md $LIB/atomic_load_volatile.md
diff original/sync/atomic_store_volatile.md $LIB/atomic_store_volatile.md

# The only assume statements are the bodies of the 4 trusted lemmas T7a-T7d (README.md).
[ "$(grep -c 'assume' verified/sync/atomic.rs)" = 4 ]
[ "$(grep -c '{ assume(false); } // TRUST T7[abcd]$' verified/sync/atomic.rs)" = 4 ]
