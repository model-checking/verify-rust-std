#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "$0")/suite.sh"

if (( $# )); then
    printf 'Usage: bash verify.sh\n' >&2
    exit 2
fi

stage_vec
printf 'PASS  byte-identical source snapshots\n'
audit_into_iter_bridge
audit_assumptions
audit_wrappers
printf 'PASS  assumptions, wrapper contracts and Rust bridge audit\n'

for tree in original with-directives; do
    rustc +"$nightly" "${rustc_args[@]}" --crate-type=rlib --emit=metadata \
        -o "$tree.rmeta" "$tree/lib.rs" > "$tree.rustc" 2>&1 || { diagnostic "$tree.rustc"; exit 1; }
    printf 'PASS  rustc %s\n' "$tree"
done

# The exact diffs and both type checks cover the named lifetime, callback,
# pointer cast and mutable-local borrow bridges.
cp -R with-directives native-directives
sed -i 's/^        self\.ptr\.as_ptr() as \*mut T$/        self.non_null::<T>().as_ptr()/' native-directives/raw_vec/mod.rs
cp -- original/vec/extract_if.rs native-directives/vec/extract_if.rs
cp -- original/vec/into_iter.rs native-directives/vec/into_iter.rs
cp -- original/vec/spec_extend.rs native-directives/vec/spec_extend.rs
cp -- original/vec/spec_from_iter.rs native-directives/vec/spec_from_iter.rs
run_refinement --ignore-directives original/lib.rs native-directives/lib.rs > directives.rc 2>&1 ||
    { diagnostic directives.rc; exit 1; }
printf 'PASS  native original to with-directives (%s)\n' "$(tail -1 directives.rc)"
failed=0
if run_refinement with-directives/lib.rs verified/lib.rs > verified.rc 2>&1; then
    printf 'PASS  native with-directives to verified (%s)\n' "$(tail -1 verified.rc)"
else
    diagnostic verified.rc
    failed=1
fi

if run_vf > verified.vf 2>&1 && grep -q '^0 errors found' verified.vf; then
    printf 'PASS  VeriFast (%s)\n' "$(tail -1 verified.vf)"
else
    diagnostic verified.vf
    failed=1
fi

if ! run_unwind_check; then
    failed=1
fi

if (( failed == 0 )); then
    require_targets verified.vf verified.rc
fi

stage_smoke
collect_assumptions smoke-verified > smoke.assumptions
collect_qualified_assumptions smoke-verified > smoke.qualified
diff -u assumptions.actual smoke.assumptions
diff -u verified.qualified smoke.qualified
if run_vf_tree smoke-verified > smoke.vf 2>&1 && grep -q '^0 errors found' smoke.vf; then
    for client in collect_underreporting byte_initialization signed_and_unit_initialization collect_into_iter_branches \
        deque_transfers extend_with_borrowed_allocator extend_non_copy remaining_from_both_ends \
        edit_remaining_slice edit_borrowed_slice fold_advanced extract_with_holes smoke_extract \
        forget_keeps_owned_allocation; do
        grep -Fq "Verifying function 'vec::into_iter::$client'" smoke.vf
    done
    grep -Fq "Verifying function 'vec::extract_if::smoke_extract_loan'" smoke.vf
    printf 'PASS  smoke client (%s)\n' "$(tail -1 smoke.vf)"
else
    diagnostic smoke.vf
    failed=1
fi
exit "$failed"
