#!/usr/bin/env bash
# Verify that Kani atomic intrinsic wrapper contracts accept legal orderings and
# reject all 8 illegal AtomicOrdering instantiations using direct callsite contract
# assertions (zero #[kani::stub_verified]).
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../../../.." && pwd)
kani=${KANI:-"$repo/kani_build/scripts/kani"}
if [[ ! -f $kani ]]; then
    echo "Kani script not found: $kani (set KANI=/path/to/kani_build/scripts/kani)" >&2
    exit 1
fi
expected_commit=$(awk -F'"' '/^commit[[:space:]]*=/{print $2; exit}' "$repo/tool_config/kani-version.toml")
if [[ -z $expected_commit ]]; then
    echo "Failed to read pinned Kani commit from $repo/tool_config/kani-version.toml" >&2
    exit 1
fi
kani_root=$(cd "$(dirname "$kani")/.." && pwd)
actual_commit=$(git -C "$kani_root" rev-parse --verify HEAD 2>/dev/null || true)
echo "Pinned Kani commit: $expected_commit; active checkout ($kani_root): ${actual_commit:-<none>}"
if [[ $actual_commit != "$expected_commit" ]]; then
    echo "Refusing to run against unpinned Kani commit (expected $expected_commit, got ${actual_commit:-none})." >&2
    exit 1
fi
if ! git -C "$kani_root" diff --quiet HEAD; then
    echo "Refusing to run against dirty Kani checkout: $kani_root" >&2
    exit 1
fi
"$kani" --version

tmp=$(mktemp -d "${TMPDIR:-/tmp}/ch7-kani-neg-order.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT

# Copy library/ excluding any ignored top-level library/target build cache.
lib_copy="$tmp/library"
mkdir -p "$lib_copy"
shopt -s dotglob nullglob
for entry in "$repo/library/"*; do
    name=$(basename "$entry")
    if [[ $name == target ]]; then
        continue
    fi
    cp -a "$entry" "$lib_copy/$name"
done
shopt -u dotglob nullglob

intrinsics="$lib_copy/core/src/intrinsics/mod.rs"
cat > "$tmp/harnesses.rs" <<'RS'
    #[kani::proof]
    fn pos_intrinsic_atomic_load_relaxed() {
        let src: u32 = kani::any();
        let _ = unsafe { atomic_load_wrapper::<u32, { AtomicOrdering::Relaxed }>(&src) };
        kani::cover(true, "direct positive atomic_load_wrapper: reached after call");
    }

    #[kani::proof]
    fn pos_intrinsic_atomic_store_relaxed() {
        let mut dst: u32 = kani::any();
        let val: u32 = kani::any();
        unsafe { atomic_store_wrapper::<u32, { AtomicOrdering::Relaxed }>(&mut dst, val) };
        kani::cover(true, "direct positive atomic_store_wrapper: reached after call");
    }

    #[kani::proof]
    fn pos_intrinsic_atomic_cxchg_relaxed_relaxed() {
        let mut dst: u32 = kani::any();
        let old: u32 = kani::any();
        let new: u32 = kani::any();
        let _ = unsafe {
            atomic_cxchg_wrapper::<u32, { AtomicOrdering::Relaxed }, { AtomicOrdering::Relaxed }>(
                &mut dst,
                old,
                new,
            )
        };
        kani::cover(true, "direct positive atomic_cxchg_wrapper: reached after call");
    }

    #[kani::proof]
    fn pos_intrinsic_atomic_cxchgweak_relaxed_relaxed() {
        let mut dst: u32 = kani::any();
        let old: u32 = kani::any();
        let new: u32 = kani::any();
        let _ = unsafe {
            atomic_cxchgweak_wrapper::<u32, { AtomicOrdering::Relaxed }, { AtomicOrdering::Relaxed }>(
                &mut dst,
                old,
                new,
            )
        };
        kani::cover(true, "direct positive atomic_cxchgweak_wrapper: reached after call");
    }

    #[kani::proof]
    fn neg_intrinsic_atomic_load_release() {
        let src: u32 = 0;
        let _ = unsafe { atomic_load_wrapper::<u32, { AtomicOrdering::Release }>(&src) };
    }

    #[kani::proof]
    fn neg_intrinsic_atomic_load_acqrel() {
        let src: u32 = 0;
        let _ = unsafe { atomic_load_wrapper::<u32, { AtomicOrdering::AcqRel }>(&src) };
    }

    #[kani::proof]
    fn neg_intrinsic_atomic_store_acquire() {
        let mut dst: u32 = 0;
        unsafe { atomic_store_wrapper::<u32, { AtomicOrdering::Acquire }>(&mut dst, 1) };
    }

    #[kani::proof]
    fn neg_intrinsic_atomic_store_acqrel() {
        let mut dst: u32 = 0;
        unsafe { atomic_store_wrapper::<u32, { AtomicOrdering::AcqRel }>(&mut dst, 1) };
    }

    #[kani::proof]
    fn neg_intrinsic_atomic_cxchg_fail_release() {
        let mut dst: u32 = 0;
        let _ = unsafe {
            atomic_cxchg_wrapper::<u32, { AtomicOrdering::Relaxed }, { AtomicOrdering::Release }>(
                &mut dst,
                0,
                1,
            )
        };
    }

    #[kani::proof]
    fn neg_intrinsic_atomic_cxchg_fail_acqrel() {
        let mut dst: u32 = 0;
        let _ = unsafe {
            atomic_cxchg_wrapper::<u32, { AtomicOrdering::Relaxed }, { AtomicOrdering::AcqRel }>(
                &mut dst,
                0,
                1,
            )
        };
    }

    #[kani::proof]
    fn neg_intrinsic_atomic_cxchgweak_fail_release() {
        let mut dst: u32 = 0;
        let _ = unsafe {
            atomic_cxchgweak_wrapper::<u32, { AtomicOrdering::Relaxed }, { AtomicOrdering::Release }>(
                &mut dst,
                0,
                1,
            )
        };
    }

    #[kani::proof]
    fn neg_intrinsic_atomic_cxchgweak_fail_acqrel() {
        let mut dst: u32 = 0;
        let _ = unsafe {
            atomic_cxchgweak_wrapper::<u32, { AtomicOrdering::Relaxed }, { AtomicOrdering::AcqRel }>(
                &mut dst,
                0,
                1,
            )
        };
    }
RS

# Insert the 12 direct callsite harnesses right before the closing brace after harness_intrinsic_atomic_cxchgweak_seqcst_seqcst.
awk -v hfile="$tmp/harnesses.rs" '
    /harness_intrinsic_atomic_cxchgweak_seqcst_seqcst,/ { armed = 1 }
    armed && $0 == "}" {
        while ((getline line < hfile) > 0) print line
        close(hfile)
        inserted++
        armed = 0
    }
    { print }
    END { if (inserted != 1) exit 2 }
' "$intrinsics" > "$tmp/mod.rs.patched"
mv "$tmp/mod.rs.patched" "$intrinsics"

export CARGO_BUILD_JOBS=1 RAYON_NUM_THREADS=1 CARGO_INCREMENTAL=0
log="$tmp/kani.log"
set +e
"$kani" verify-std "$lib_copy" \
    -Z unstable-options -Z function-contracts -Z mem-predicates -Z float-lib \
    -Z c-ffi -Z loop-contracts -Z quantifiers \
    --jobs=1 --output-format=regular --target-dir "$tmp/target" \
    --harness pos_intrinsic_atomic_ --harness neg_intrinsic_atomic_ \
    --cbmc-args --object-bits 12 > "$log" 2>&1
rc=$?
set -e
if [[ $rc -eq 0 ]]; then
    echo "Expected Kani negative ordering harnesses to fail, but command exited 0" >&2
    tail -n 40 "$log" >&2
    exit 1
fi

extract_block() {
    awk -v h="Checking harness ${1}..." '
        $0 == h { p = 1 }
        p && /^Checking harness / && $0 != h { exit }
        p { print }
    ' "$log"
}

declare -A pos_cover=(
    [intrinsics::verify::pos_intrinsic_atomic_load_relaxed]='direct positive atomic_load_wrapper: reached after call'
    [intrinsics::verify::pos_intrinsic_atomic_store_relaxed]='direct positive atomic_store_wrapper: reached after call'
    [intrinsics::verify::pos_intrinsic_atomic_cxchg_relaxed_relaxed]='direct positive atomic_cxchg_wrapper: reached after call'
    [intrinsics::verify::pos_intrinsic_atomic_cxchgweak_relaxed_relaxed]='direct positive atomic_cxchgweak_wrapper: reached after call'
)

for name in \
    intrinsics::verify::pos_intrinsic_atomic_load_relaxed \
    intrinsics::verify::pos_intrinsic_atomic_store_relaxed \
    intrinsics::verify::pos_intrinsic_atomic_cxchg_relaxed_relaxed \
    intrinsics::verify::pos_intrinsic_atomic_cxchgweak_relaxed_relaxed
do
    block=$(extract_block "$name")
    if [[ -z $block ]] || ! grep -Fq 'VERIFICATION:- SUCCESSFUL' <<< "$block"; then
        echo "Positive ordering control failed: $name" >&2
        printf '%s\n' "$block" >&2
        exit 1
    fi
    if ! awk -v desc="${pos_cover[$name]}" '
        /^Check [0-9]+: / { st = ""; ok_desc = 0 }
        /^[[:space:]]*- Status: SATISFIED$/ { st = "SATISFIED" }
        index($0, "- Description: \"" desc "\"") > 0 { ok_desc = 1 }
        st == "SATISFIED" && ok_desc { found = 1 }
        END { exit(found ? 0 : 1) }
    ' <<< "$block"; then
        echo "Missing satisfied post-call cover for positive control: $name" >&2
        printf '%s\n' "$block" >&2
        exit 1
    fi
    echo "PASS accepted legal ordering: $name"
done

declare -A expected=(
    [intrinsics::verify::neg_intrinsic_atomic_load_release]='ORD == AtomicOrdering::Relaxed || ORD == AtomicOrdering::Acquire'
    [intrinsics::verify::neg_intrinsic_atomic_load_acqrel]='ORD == AtomicOrdering::Relaxed || ORD == AtomicOrdering::Acquire'
    [intrinsics::verify::neg_intrinsic_atomic_store_acquire]='ORD == AtomicOrdering::Relaxed || ORD == AtomicOrdering::Release'
    [intrinsics::verify::neg_intrinsic_atomic_store_acqrel]='ORD == AtomicOrdering::Relaxed || ORD == AtomicOrdering::Release'
    [intrinsics::verify::neg_intrinsic_atomic_cxchg_fail_release]='ORD_FAIL == AtomicOrdering :: Relaxed || ORD_FAIL == AtomicOrdering :: Acquire'
    [intrinsics::verify::neg_intrinsic_atomic_cxchg_fail_acqrel]='ORD_FAIL == AtomicOrdering :: Relaxed || ORD_FAIL == AtomicOrdering :: Acquire'
    [intrinsics::verify::neg_intrinsic_atomic_cxchgweak_fail_release]='ORD_FAIL == AtomicOrdering :: Relaxed || ORD_FAIL == AtomicOrdering :: Acquire'
    [intrinsics::verify::neg_intrinsic_atomic_cxchgweak_fail_acqrel]='ORD_FAIL == AtomicOrdering :: Relaxed || ORD_FAIL == AtomicOrdering :: Acquire'
)

for name in \
    intrinsics::verify::neg_intrinsic_atomic_load_release \
    intrinsics::verify::neg_intrinsic_atomic_load_acqrel \
    intrinsics::verify::neg_intrinsic_atomic_store_acquire \
    intrinsics::verify::neg_intrinsic_atomic_store_acqrel \
    intrinsics::verify::neg_intrinsic_atomic_cxchg_fail_release \
    intrinsics::verify::neg_intrinsic_atomic_cxchg_fail_acqrel \
    intrinsics::verify::neg_intrinsic_atomic_cxchgweak_fail_release \
    intrinsics::verify::neg_intrinsic_atomic_cxchgweak_fail_acqrel
do
    block=$(extract_block "$name")
    if [[ -z $block ]]; then
        echo "Missing harness in Kani output: $name" >&2
        tail -n 60 "$log" >&2
        exit 1
    fi
    if ! grep -Fq 'VERIFICATION:- FAILED' <<< "$block"; then
        echo "Harness did not fail as expected: $name" >&2
        printf '%s\n' "$block" >&2
        exit 1
    fi
    if ! grep -Fq "Failed Checks: ${expected[$name]}" <<< "$block"; then
        echo "Unexpected failure check for $name" >&2
        printf '%s\n' "$block" >&2
        exit 1
    fi
    echo "PASS rejected illegal ordering: $name"
done

if ! grep -Fq 'Complete - 4 successfully verified harnesses, 8 failures, 12 total.' "$log"; then
    echo "Unexpected Kani summary" >&2
    tail -n 30 "$log" >&2
    exit 1
fi
echo "All 4/4 legal controls accepted and 8/8 Kani negative ordering contract checks rejected."
