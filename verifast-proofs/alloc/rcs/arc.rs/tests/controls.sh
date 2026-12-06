#!/usr/bin/env bash
set -euo pipefail
tests=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd -- "$scratch"
export RUSTUP_TOOLCHAIN=nightly-2026-09-25

case $# in
    0)
        bash "$tests/../prepare-verifier.sh" "$scratch"
        bin=$scratch/bin
        nov=$(rustup which --toolchain nightly-2026-11-21 rustc)
        ;;
    2) bin=$1; nov=$2 ;;
    *) echo 'Usage: controls.sh [verifier-bin repository-rustc]' >&2; exit 2 ;;
esac
positives=0
negatives=0
refinements=0

check() {
    "$bin/verifast" -skip_specless_fns -rustc_args '--edition 2024' "$1" > control.log 2>&1 || {
        cat control.log >&2
        return 1
    }
    awk -v name="${1##*/}" '
        /Detected an inconsistency after axiom instantiations/ {bad=1}
        /^0 errors found \([1-9][0-9]* statements verified\)/ {print name, $0; successes++}
        END {exit (bad || successes != 1)}
    ' control.log
    ((++positives))
}

reject() {
    local expected=$1
    shift
    if "$@" > negative.log 2>&1; then
        echo "Unexpected acceptance of ${!#}" >&2
        return 1
    fi
    grep -Fq -- "$expected" negative.log || { cat negative.log >&2; return 1; }
    ((++negatives))
    echo "Rejected ${!#} ($expected)"
}

negative_vf() {
    reject "$2" "$bin/verifast" -skip_specless_fns -rustc_args '--edition 2024' "$1"
}

# The runtime control exercises the same uniqueness check and mutable accessor.
runtime_arc=$("$nov" --print sysroot)/lib/rustlib/src/rust/library/alloc/src/rcs/arc.rs
for method in get_mut is_unique; do
    for source in "$tests/../original/arc.rs" "$runtime_arc"; do
        awk -v method="$method" '$0 ~ "^    pub fn " method "\\(" {body=1; found++}
             body {print}
             body && /^    }$/ {body=0}
             END {if (found != 1 || body) exit 1}' "$source" > unique-body
        if [[ $source == "$runtime_arc" ]]; then diff -u snapshot-body unique-body; else mv unique-body snapshot-body; fi
    done
done
"$nov" --edition 2024 "$tests/unique-borrow.rs" -o unique-borrow
./unique-borrow
echo 'is_unique returned true across a live shared payload borrow'
echo 'Heap write/readback passed. Static Weak re-upgrade and Arc handoff returned None from get_mut'
reject 'error[E0502]' "$nov" --edition 2024 --cfg check_exclusive_borrow "$tests/unique-borrow.rs"

# Read the integer macro in the pinned rust-src. The control adds ghost
# statements on their own lines, leaving every executable line byte-identical.
core_atomics=$(rustc --print sysroot)/lib/rustlib/src/rust/library/core/src/sync/atomic.rs
awk '/^            pub fn try_update\($/ { method = 1 }
     method && /^                let mut prev = self.load\(fetch_order\);$/ { copy = 1 }
     copy { print }
     copy && /^                Err\(prev\)$/ { found = 1; exit }
     END { if (!found) exit 1 }' "$core_atomics" > pinned-loop
awk '/^                let mut prev = self.load\(fetch_order\);$/ { copy = 1 }
     copy && /^[[:space:]]*\/\*@/ { ghost = 1 }
     copy && !ghost { print }
     ghost && /@\*\/[[:space:]]*$/ { ghost = 0 }
     copy && /^                Err\(prev\)$/ { found = 1; exit }
     END { if (!found || ghost) exit 1 }' "$tests/try-update.rs" > control-loop
diff -u pinned-loop control-loop
echo 'try_update loop matches pinned rust-src'

for input in release-sequence retirement weak-cas overflow acquire-load try-update static-origin raw-address pair nonnull-as-ref; do
    check "$tests/$input.rs"
done
sed 's/NonZeroUsize>(usize::MAX)/NonZeroUsize>(usize::MAX - 1)/' "$tests/sentinel-abi.rs" > wrong_sentinel_bits.rs
reject 'error[E0080]' "$nov" --edition 2024 --crate-type lib --emit metadata wrong_sentinel_bits.rs
sed "s/\[\_\](<T>.share)('a, ?t, tag);/exists::<thread_id_t>(?t);/" "$tests/nonnull-as-ref.rs" > unshared-dst.rs
negative_vf unshared-dst.rs 'No matching heap chunks: [_]share(T_typeid)'
sed 's/tag, false);/tag, true);/g' "$tests/nonnull-as-ref.rs" > unpinned-header.rs
negative_vf unpinned-header.rs 'No matching heap chunks: arc_header_read(T_typeid)'
for ty in X Y; do
    sed -E "s/^fn pair/unsafe fn pair/;s/ &\\*\\& <$ty>.own\\(t, [xy]\\)//" "$tests/pair.rs" > "missing-$ty.rs"
    negative_vf "missing-$ty.rs" "No matching heap chunks: own(${ty}_typeid)"
done
sed '/^[[:space:]]*atomic::fence(Acquire);/d' "$tests/release-sequence.rs" > missing_fence.rs
negative_vf missing_fence.rs 'std::sync::atomic::delivered'
sed '/^[[:space:]]*atomic::fence(Acquire);/d' "$tests/retirement.rs" > unfenced_retirement.rs
negative_vf unfenced_retirement.rs 'std::sync::atomic::delivered'
sed 's/if n == 1 { payload(p)() } else { true }/true/' "$tests/retirement.rs" > missing_retired_payload.rs
negative_vf missing_retired_payload.rs 'No matching heap chunks: std::sync::atomic::retiring_resource(std::sync::atomic::SubRetiring(True, payload(p)))()'
sed 's/a.store(1, Release)/a.store(1, Relaxed)/' "$tests/release-sequence.rs" > relaxed_store.rs
negative_vf relaxed_store.rs 'Ordering::Relaxed = std::sync::atomic::Ordering::Release'
sed 's/ || result == std::result::Result::Err(0)//' "$tests/weak-cas.rs" > must_succeed.rs
negative_vf must_succeed.rs 'Cannot prove'
sed '/core::process::abort_immediate();/d' "$tests/overflow.rs" > no_abort.rs
negative_vf no_abort.rs 'No matching heap chunks: thread_token'
sed 's/a.load(Acquire)/a.load(core::sync::atomic::Ordering::Relaxed)/' "$tests/acquire-load.rs" > relaxed_acquisition.rs
negative_vf relaxed_acquisition.rs 'Cannot prove std::sync::atomic::ObserveAcquire = std::sync::atomic::Observe'
sed 's/unsafe { \*p }/unsafe { *(p as *mut u8) = 17; *p }/' "$tests/acquire-load.rs" > exclusive_read.rs
negative_vf exclusive_read.rs 'No matching heap chunks: points_to_<u8>'
sed 's/visible_since(startup, history, 0) == true/visible_since(startup, history, 0) == false/' "$tests/acquire-load.rs" > stale-startup.rs
negative_vf stale-startup.rs 'Cannot prove'
sed 's/visible_since(startup, history, 1) == false/visible_since(startup, history, 1) == true/' "$tests/acquire-load.rs" > preclone-startup.rs
negative_vf preclone-startup.rs 'Cannot prove'
sed 's/ViaAcquire(x.sender, ref_origin(a), 1,/ViaAcquire(t, ref_origin(a), 1,/' "$tests/acquire-load.rs" > wrong-release-writer.rs
negative_vf wrong-release-writer.rs 'acquire_read'
sed 's/ViaAcquire(x.sender, ref_origin(a), 1,/ViaAcquire(x.sender, ref_origin(a), 0,/' "$tests/acquire-load.rs" > wrong-acquire-value.rs
negative_vf wrong-acquire-value.rs 'acquire_read'
sed 's/write_read_floor(reader, allocation)) == true/write_read_floor(reader, allocation)) == false/' "$tests/acquire-load.rs" > heap-birth-hides-peer.rs
negative_vf heap-birth-hides-peer.rs 'Cannot prove'

sed 's/Err(next_prev) => prev = next_prev/Err(next_prev) => return Err(next_prev)/' "$tests/try-update.rs" > early_retry_exit.rs
negative_vf early_retry_exit.rs 'std::sync::atomic::cas_return(std::result::Result::Ok(fst(proposal)), r)'

sed 's/let b = NonNull::from(\&FIRST)/let b = NonNull::from(\&SECOND)/' "$tests/static-origin.rs" > wrong_origin.rs
negative_vf wrong_origin.rs 'No matching heap chunks: [_]std::verifast::local_static_origin'
sed 's/result == (p as pointer).address/result != (p as pointer).address/' "$tests/raw-address.rs" > wrong_address.rs
negative_vf wrong_address.rs 'Cannot prove'
sed "s/x: \&'a T/x: \&'a mut T/" "$tests/static-origin.rs" > mutable_source.rs
negative_vf mutable_source.rs 'No such function: std::convert::From::from'
cat >variance.rs <<'RS'
#![feature(rustc_attrs)]
pub struct Arc<
    #[rustc_assert_variance(covariant)] T: ?Sized,
>(*const T);
RS
"$nov" --emit=metadata --crate-type lib variance.rs
sed 's/\*const T/*mut T/' variance.rs > invariant.rs
reject 'expected to be covariant' "$nov" --emit=metadata --crate-type lib invariant.rs

mkdir variance
cat > variance/lib.rs <<'RS'
#![no_std]
#![feature(rustc_attrs)]
mod arc;
RS
cat > variance/arc.rs <<'RS'
pub struct Arc<
    #[rustc_assert_variance(covariant)] T: ?Sized,
>(*const T);
const _: () = assert!(stringify!(#[rustc_assert_variance(covariant)]).as_bytes()[0] == b'#');
pub fn example() -> u8
/*@ req true; @*/
/*@ ens result == 3; @*/
/*@ on_unwind_ens false; @*/
{ 3 }
RS
check variance/lib.rs
sed -i 's/^    #\[rustc_assert_variance(covariant)\]/    #[rustc_assert_variance(invariant)]/' variance/arc.rs
negative_vf variance/lib.rs 'rustc_assert_variance'

mkdir original verified
cat >original/lib.rs <<'RS'
#![no_std]
use core::sync::atomic::AtomicUsize;
static A: AtomicUsize = AtomicUsize::new(1);
static B: AtomicUsize = AtomicUsize::new(1);
pub fn counter() -> &'static AtomicUsize { &A }
RS
sed 's/{ \&A }/{ \/\* same object \*\/ \&A }/' original/lib.rs > verified/lib.rs
"$bin/refinement-checker" --rustc-args '--edition 2024' original/lib.rs verified/lib.rs > native.log 2>&1
grep -Fx 'No refinement errors found' native.log
((++refinements))
sed 's/{ \&A }/{ \&B }/' original/lib.rs > verified/lib.rs
reject 'are not equal' "$bin/refinement-checker" --rustc-args '--edition 2024' original/lib.rs verified/lib.rs

printf 'Controls passed: %d positive VeriFast, %d expected rejections, %d positive refinement\n' "$positives" "$negatives" "$refinements"
