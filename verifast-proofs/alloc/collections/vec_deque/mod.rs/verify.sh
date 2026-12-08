#!/usr/bin/env bash
set -e -x

cd "$(dirname "$0")"

export PATH="$(cd ../../../.. && pwd):$PATH"
export VFVERSION=26.10

# Resolve VERIFAST_HOME via repo setup-verifast-home
. ../../../../setup-verifast-home

if ! rustup toolchain list | grep -q '^nightly-2026-09-25'; then
  rustup toolchain install nightly-2026-09-25
fi

# 1. Verify deterministic sync of verified/raw_vec_mod.rs against Ch. 19 #422
python3 sync_raw_vec.py --check

# 2. Verify zero drift against library/
if ! diff original/vec_deque_mod.rs ../../../../../library/alloc/src/collections/vec_deque/mod.rs; then
  echo "::error title=Out of date::original/vec_deque_mod.rs differs from library/alloc/src/collections/vec_deque/mod.rs"
  false
fi
if ! diff original/drain.rs ../../../../../library/alloc/src/collections/vec_deque/drain.rs; then
  echo "::error title=Out of date::original/drain.rs differs from library/alloc/src/collections/vec_deque/drain.rs"
  false
fi
if ! diff original/iter.rs ../../../../../library/alloc/src/collections/vec_deque/iter.rs; then
  echo "::error title=Out of date::original/iter.rs differs from library/alloc/src/collections/vec_deque/iter.rs"
  false
fi
if ! diff original/iter_mut.rs ../../../../../library/alloc/src/collections/vec_deque/iter_mut.rs; then
  echo "::error title=Out of date::original/iter_mut.rs differs from library/alloc/src/collections/vec_deque/iter_mut.rs"
  false
fi
if ! diff original/raw_vec_mod.rs ../../../../../library/alloc/src/raw_vec/mod.rs; then
  echo "::error title=Out of date::original/raw_vec_mod.rs differs from library/alloc/src/raw_vec/mod.rs"
  false
fi

# 3. Compile pass-through safety proc-macro stub for #[safety::requires] in iter.rs/iter_mut.rs
STAGE="$(mktemp -d)"
trap 'rm -rf "$STAGE"' EXIT

[[ "$(uname)" == "Darwin" ]] && SO_EXT="dylib" || SO_EXT="so"
SAFETY_LIB="$STAGE/libsafety.$SO_EXT"
rustc +nightly-2026-09-25 --edition 2021 --crate-type proc-macro --crate-name safety safety_stub.rs -o "$SAFETY_LIB"

# 4. Stage original/, with-directives/, verified/ trees
python3 stage_alloc.py "$VERIFAST_HOME" "$STAGE"

# 5. Verify with stock VeriFast 26.10 + full two-step refinement check
verifast -extern_spec "slice_iter_spec=$PWD/slice_iter_spec.rsspec" -rustc_args "--edition 2024 --extern safety=$SAFETY_LIB" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/verified/lib.rs"
refinement-checker --rustc-args "--edition 2024 --extern safety=$SAFETY_LIB" "$STAGE/with-directives/lib.rs" "$STAGE/verified/lib.rs" > /dev/null
refinement-checker --ignore-directives --rustc-args "--edition 2024 --extern safety=$SAFETY_LIB" "$STAGE/original/lib.rs" "$STAGE/with-directives/lib.rs" > /dev/null

# 6. Verify non-vacuity clients (0 assume, 0 assume_correct) against the verified specs
cp client_nonvacuity.rs "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs"
printf '\nmod client_nonvacuity;\n' >> "$STAGE/verified/collections/vec_deque/mod.rs"
for fn_name in client_call_range client_call_range_mut client_call_drain client_contiguous_and_bulk client_wrapped_generic client_zst_generic client_zst_unit client_unsafe_contracts client_from_contiguous_raw_parts_nonzero client_exercise_drain_drop_wrappers client_exercise_drop_guard_wrappers client_drop_wrappers; do
  L=$(grep -n "fn $fn_name" "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs" | head -n1 | cut -d: -f1)
  verifast -allow_dead_code -extern_spec "slice_iter_spec=$PWD/slice_iter_spec.rsspec" -rustc_args "--edition 2024 --extern safety=$SAFETY_LIB" -skip_specless_fns -ignore_unwind_paths -allow_assume -focus "$STAGE/verified/collections/vec_deque/client_nonvacuity.rs:$L" "$STAGE/verified/lib.rs"
done
