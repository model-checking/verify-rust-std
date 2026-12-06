#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
proof=$here/../arc.rs
export RUSTUP_TOOLCHAIN=nightly-2026-09-25
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
cd -- "$build"
bash "$proof/prepare-verifier.sh" "$PWD"
flags=$(<rust-flags)
vf=(bin/verifast -extern_spec "$(<pointer-spec)" -ignore_unwind_paths -allow_ignore_ref_creation -skip_specless_fns -allow_dead_code -rustc_args "$flags")
refine=(bin/refinement-checker --rustc-args "$flags" original/lib.rs)
ln -s "$proof/original" original
mkdir input verified
cp "$proof/verified/lib.rs" input/
cp input/lib.rs verified/
diff -u original/arc.rs "$proof/../../../../library/alloc/src/rcs/arc.rs"

# Check both tools on the same unmutated input before classifying a rejection.
bash "$proof/prepare-verifier.sh" --proof-source "$proof/verified/arc.rs" > verified/arc.rs
"${vf[@]}" verified/lib.rs > clean.log 2>&1 || { cat clean.log >&2; exit 1; }
grep -E '^0 errors found \([1-9][0-9]* statements verified\)' clean.log
if grep -Fq 'Detected an inconsistency after axiom instantiations' clean.log; then exit 1; fi
"${refine[@]}" "$proof/verified/lib.rs" > clean-refinement.log 2>&1 || { cat clean-refinement.log >&2; exit 1; }
grep -Fx 'No refinement errors found' clean-refinement.log

count=0
for change in "$here"/mutations/*.patch; do
    name=${change##*/}
    name=${name%.patch}
    case $name in
        arc-drop-acquire|try-unwrap-acquire|into-inner-acquire) expected='error: No matching heap chunks: .*atomic::delivered\(cons\(arc::last_heap_strong' ;;
        weak-drop-acquire) expected='error: No matching heap chunks: .*atomic::delivered\(cons\(arc::last_heap_weak' ;;
        arc-drop-release|unique-arc-into-arc-release) expected='error: Cannot prove condition.*Ordering::Relaxed = .*Ordering::Release' ;;
        upgrade-zero) expected='error: Cannot prove condition.*checked_increment_returns\(n, .*Option::Some' ;;
        unique-acquire) expected='error: Cannot prove condition.*ObserveAfterCas.* = .*::Observe\.' ;;
        assume-init-clear) expected="error: Cannot prove that 'std::mem::MaybeUninit::inner.*is not an instance of constructor 'none'" ;;
        slice-assume-init-clear) expected='error: Cannot prove condition.*std::mem::MaybeUninit::inner\(.* = some\(' ;;
        *) echo "Missing expected diagnostics for $name" >&2; exit 1 ;;
    esac
    case $name in
        arc-drop-acquire|weak-drop-acquire) difference='^Original: .*core::sync::atomic::fence\(' ;;
        try-unwrap-acquire|into-inner-acquire) difference='^ERROR: In function arc::Arc::<T, A>::(try_unwrap|into_inner), cannot prove that the terminator' ;;
        arc-drop-release|unique-arc-into-arc-release) difference='are not equal: EnumValue Release \[\] versus EnumValue Relaxed' ;;
        unique-acquire) difference='are not equal: EnumValue Acquire \[\] versus EnumValue Relaxed' ;;
        upgrade-zero) difference='^ERROR: .*::upgrade::checked_increment, .* are not equal' ;;
        slice-assume-init-clear) difference='^ *[0-9]+: RawPtr \*\(mut _[0-9]+\)\.2$' ;;
        assume-init-clear) difference='The constants FnDef std::ptr::NonNull::<T>::cast .* and FnDef std::ptr::NonNull::<T>::as_ptr .* are not equal' ;;
    esac
    cp "$proof/verified/arc.rs" input/arc.rs
    patch --batch --forward --fuzz=0 -p1 -d input < "$change"
    bash "$proof/prepare-verifier.sh" --proof-source input/arc.rs > verified/arc.rs
    if "${vf[@]}" verified/lib.rs > mutant.log 2>&1; then
        echo "VeriFast accepted $name" >&2; exit 1
    fi
    if ! grep -Eq "$expected" mutant.log; then cat mutant.log >&2; exit 1; fi
    if "${refine[@]}" input/lib.rs > mutant-refinement.log 2>&1; then
        echo "Native refinement accepted $name" >&2; exit 1
    fi
    if ! grep -Eq "$difference" mutant-refinement.log; then cat mutant-refinement.log >&2; exit 1; fi
    if [[ $name == slice-assume-init-clear ]]; then
        cast_line=$(awk '/pub unsafe fn assume_init\(self\) -> Arc<\[T\], A>/ { slice = 1 }
                         slice && /Arc::from_ptr_in\(ptr.as_ptr\(\) as _, alloc\)/ { print NR; exit }' original/arc.rs)
        [[ -n $cast_line ]]
        grep -Fq "SourceInfo original/arc.rs:$cast_line:" mutant-refinement.log
    fi
    printf '%s rejected by VeriFast and native refinement\n' "$name"
    ((++count))
done
[[ $count == 10 ]]
printf 'Verified %d production mutations with both checkers\n' "$count"
