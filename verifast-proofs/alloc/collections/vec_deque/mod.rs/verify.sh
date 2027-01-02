#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/suite.sh"
if (( $# )); then echo 'Usage: bash verify.sh' >&2; exit 2; fi

stage_vec_deque
printf 'PASS  source snapshots\n'
audit_assumptions verified
audit_wrappers verified

status=0
if run_refinement --ignore-directives original/lib.rs with-directives/lib.rs > directives.rc 2>&1 &&
    grep -Fxq 'No refinement errors found' directives.rc; then
    printf 'PASS  original to with-directives: %s\n' "$(tail -1 directives.rc)"
else
    diagnostic directives.rc
    status=1
fi
if run_refinement with-directives/lib.rs verified/lib.rs > verified.rc 2>&1 &&
    grep -Fxq 'No refinement errors found' verified.rc; then
    printf 'PASS  with-directives to verified: %s\n' "$(tail -1 verified.rc)"
else
    diagnostic verified.rc
    status=1
fi

if grep -En '(^|[^[:alnum:]_])assume(_correct)?([^[:alnum:]_]|$)' "$positive/client.rs"; then
    printf 'Unexpected assumption in client.rs\n' >&2
    exit 1
fi
# The client calls the proof contracts. Stage 2 compares only library code.
stage_client verified
if run_vf verified > verified.vf 2>&1 && grep -Eq '^0 errors found([[:space:]]|$)' verified.vf; then
    printf 'PASS  VeriFast: %s\n' "$(tail -1 verified.vf)"
else
    diagnostic verified.vf
    status=1
fi
require_log verified.rc 'Checking function body collections::TryReserveError::kind' || status=1
require_log verified.rc 'Checking function body alloc::handle_alloc_error' || status=1
require_raw_vec_targets verified.vf verified.rc || status=1
require_vec_deque_targets verified.vf verified.rc || status=1
for client in push_replace_pop reserve_and_rotate split_filter_trim wrapped_views \
              mutable_slices mutable_range shared_range shared_byte drain_ends remaining_view finish_drop; do
    require_log verified.vf "Verifying function 'collections::vec_deque::drain::$client'" || status=1
done
if (( status == 0 )); then printf 'PASS  client.rs (11 verified bodies, no client assumptions)\n'; fi
if run_native_smoke > smoke.log 2>&1; then
    grep -Fx 'PASS  smoke.rs (panic=abort)' smoke.log || status=1
    grep -Fx 'PASS  smoke.rs (panic=unwind)' smoke.log || status=1
else
    cat smoke.log >&2
    status=1
fi
exit "$status"
