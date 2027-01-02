#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/suite.sh"
export VFVERSION=26.10
if (( $# )); then echo 'Usage: bash verify.sh' >&2; exit 2; fi

stage_vec
audit_assumptions original verified
audit_wrappers verified
printf 'PASS  staged assumptions, wrappers and support audit\n'
printf 'PASS  source snapshots\n'
rustc +"$nightly" "${rust_args[@]}" --crate-type=rlib --emit=metadata,link original/lib.rs
rustc +"$nightly" --edition=2024 -Cpanic=abort --extern=alloc_probe=liballoc.rlib -Ldependency=. "$positive/smoke.rs" -o smoke
./smoke
printf 'PASS  native alloc smoke (push, reserve, fitting deallocation, split_off, swap_remove)\n'

run_refinement --ignore-directives original/lib.rs with-directives/lib.rs > directives.rc 2>&1 || { diagnostic directives.rc; exit 1; }
printf 'PASS  original to with-directives: %s\n' "$(tail -1 directives.rc)"
run_refinement with-directives/lib.rs verified/lib.rs > verified.rc 2>&1 || { diagnostic verified.rc; exit 1; }
printf 'PASS  with-directives to verified: %s\n' "$(tail -1 verified.rc)"

if ! run_vf verified > verified.vf 2>&1; then
    diagnostic verified.vf
    exit 1
fi
require_log verified.vf '0 errors found'
printf 'PASS  VeriFast: %s\n' "$(tail -1 verified.vf)"
require_log verified.rc 'Checking function body collections::TryReserveError::kind'
require_log verified.rc 'Checking function body alloc::handle_alloc_error'
require_inlined_bridge verified.rc append vec_as_slice_raw
require_inlined_bridge verified.rc clear vec_as_mut_slice_raw
require_inlined_bridge verified.rc '<vec::Vec<T, A> as core::ops::Drop>::drop' drop_in_place_slice
require_inlined_bridge verified.rc reserve raw_vec_reserve
require_inlined_bridge verified.rc extend_desugared size_hint_lower
require_inlined_bridge verified.rc extend_desugared saturating_add_one
for helper in vec_get_unchecked_mut apply_filter unlikely forget_guard; do
    require_inlined_bridge verified.rc retain_mut "$helper"
done
require_inlined_bridge verified.rc dedup_by same_bucket
require_inlined_bridge verified.rc dedup_tail same_bucket
require_inlined_bridge verified.rc dedup_tail forget_guard
require_vec_targets verified.vf verified.rc
