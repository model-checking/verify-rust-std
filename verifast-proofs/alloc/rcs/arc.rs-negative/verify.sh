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
mkdir input
cp "$proof/verified/lib.rs" input/
diff -u original/arc.rs "$proof/../../../../library/alloc/src/rcs/arc.rs"

# Check both tools on the same unmutated input before classifying a rejection.
"${vf[@]}" "$proof/verified/lib.rs" > clean.log 2>&1 || { cat clean.log >&2; exit 1; }
grep -E '^0 errors found \([1-9][0-9]* statements verified\)' clean.log
if grep -Fq 'Detected an inconsistency after axiom instantiations' clean.log; then exit 1; fi
"${refine[@]}" "$proof/verified/lib.rs" > clean-refinement.log 2>&1 || { cat clean-refinement.log >&2; exit 1; }
grep -Fx 'No refinement errors found' clean-refinement.log

total=0
count=0
exact=0
verified_rejections=0
native_rejections=0
for change in "$here"/mutations/*.patch; do
    name=${change##*/}
    name=${name%.patch}
    ((++total))
    case $name in
        slice-length-xor) expected='error: Cannot prove condition.*std::ptr::slice_metadata\(n\)' ;;
        new-zeroed-allocate) expected='error: No matching heap chunks: array_at_lft<u8>' ;;
        uninit-drop-layout) expected='error: No matching heap chunks: std::alloc::alloc_block_in' ;;
        initialize-strong-zero) expected='error: Cannot prove condition.*Atomic::inner.* = 1' ;;
        layout-no-padding) expected='error: Cannot prove condition.*arc::padded_tail_size' ;;
        arc-drop-acquire|try-unwrap-acquire|into-inner-acquire) expected='error: No matching heap chunks: .*atomic::delivered\(cons\(arc::last_heap_strong' ;;
        weak-drop-acquire) expected='error: No matching heap chunks: .*atomic::delivered\(cons\(arc::last_heap_weak' ;;
        arc-drop-release|new-cyclic-release|unique-arc-into-arc-release|make-mut-guard-release|make-mut-release) expected='error: Cannot prove condition.*Ordering::Relaxed = .*Ordering::Release' ;;
        make-mut-acquire) expected='error: Cannot prove condition.*Ordering::Relaxed = .*Ordering::Acquire.*CasAcquireSeq.*TakeRelaxed' ;;
        make-mut-drop-guard) expected='error: No matching heap chunks: .*(rollback_at\(|make_mut::Guard_own|own\(.*make_mut::Guard)' ;;
        upgrade-zero) expected='error: Cannot prove condition.*checked_increment_returns\(n, .*Option::Some' ;;
        unique-acquire) expected='error: Cannot prove condition.*ObserveAfterCas.* = .*::Observe\.' ;;
        assume-init-clear) expected="error: Cannot prove that 'std::mem::MaybeUninit::inner.*is not an instance of constructor 'none'" ;;
        slice-assume-init-clear) expected='error: Cannot prove condition.*std::mem::MaybeUninit::inner\(.* = some\(' ;;
        *) echo "Missing expected diagnostics for $name" >&2; exit 1 ;;
    esac
    case $name in
        slice-length-xor) difference='^ERROR: In function arc::Arc::<\[T\]>::new_zeroed_slice::{closure#1}, cannot prove that the terminator' ;;
        new-zeroed-allocate) difference='The constants FnDef std::alloc::Allocator::allocate_zeroed .* and FnDef std::alloc::Allocator::allocate .* are not equal' ;;
        uninit-drop-layout) difference='The constants FnDef arc::arcinner_layout_for_value_layout .* and FnDef std::alloc::Allocator::deallocate .* are not equal' ;;
        initialize-strong-zero) difference='The constants ScalarInt USizeValue [0-9]+ 1 at original/arc.rs:.* and ScalarInt USizeValue [0-9]+ 0 at input/arc.rs:.* are not equal' ;;
        layout-no-padding) difference='^ERROR: In function arc::arcinner_layout_for_value_layout, cannot prove that statement' ;;
        arc-drop-acquire|weak-drop-acquire) difference='^Original: .*core::sync::atomic::fence\(' ;;
        try-unwrap-acquire|into-inner-acquire) difference='^ERROR: In function arc::Arc::<T, A>::(try_unwrap|into_inner), cannot prove that the terminator' ;;
        arc-drop-release|new-cyclic-release|unique-arc-into-arc-release|make-mut-guard-release|make-mut-release) difference='are not equal: EnumValue Release \[\] versus EnumValue Relaxed' ;;
        make-mut-drop-guard) difference='The constants FnDef std::mem::forget .* and FnDef std::mem::drop .* are not equal' ;;
        unique-acquire|make-mut-acquire) difference='are not equal: EnumValue Acquire \[\] versus EnumValue Relaxed' ;;
        upgrade-zero) difference='^ERROR: .*::upgrade::checked_increment, .* are not equal' ;;
        slice-assume-init-clear) difference='^ *[0-9]+: RawPtr \*\(mut _[0-9]+\)\.2$' ;;
        assume-init-clear) difference='The constants FnDef std::ptr::NonNull::<T>::cast .* and FnDef std::ptr::NonNull::<T>::as_ptr .* are not equal' ;;
    esac
    cp "$proof/verified/arc.rs" input/arc.rs
    patch --batch --forward --fuzz=0 -p1 -d input < "$change" > patch.log || { cat patch.log >&2; exit 1; }
    if grep -Ei 'offset|fuzz' patch.log; then
        echo "$name did not apply at its recorded line" >&2
    else
        ((++exact))
    fi
    vf_ok=0
    native_ok=0
    if "${vf[@]}" input/lib.rs > mutant.log 2>&1; then
        echo "VeriFast accepted $name" >&2
    elif grep -Eq "$expected" mutant.log; then
        vf_ok=1
        ((++verified_rejections))
    else
        cat mutant.log >&2
        echo "Unexpected VeriFast diagnostic for $name" >&2
    fi
    if "${refine[@]}" input/lib.rs > mutant-refinement.log 2>&1; then
        echo "Native refinement accepted $name" >&2
    elif grep -Eq "$difference" mutant-refinement.log; then
        native_ok=1
    else
        cat mutant-refinement.log >&2
        echo "Unexpected native refinement diagnostic for $name" >&2
    fi
    if (( native_ok )); then
        ((++native_rejections))
    else
        continue
    fi
    if [[ $name == new-cyclic-release ]]; then
        publication=$(awk '/let prev_value = \(\*inner\)\.strong\.fetch_add\(1, Release\)/ { print NR; found++ } END { exit (found != 1) }' original/arc.rs)
        grep -Fq "operand of original/arc.rs:$publication:" mutant-refinement.log
    fi
    if [[ $name == slice-assume-init-clear ]]; then
        cast_line=$(awk '/pub unsafe fn assume_init\(self\) -> Arc<\[T\], A>/ { slice = 1 }
                         slice && /Arc::from_ptr_in\(ptr.as_ptr\(\) as _, alloc\)/ { print NR; exit }' original/arc.rs)
        [[ -n $cast_line ]]
        grep -Fq "SourceInfo original/arc.rs:$cast_line:" mutant-refinement.log
    fi
    if [[ $name == make-mut-* ]]; then
        case $name in
            make-mut-acquire) statement='this.inner().strong.compare_exchange(1, 0, Acquire, Relaxed)' ;;
            make-mut-guard-release) statement='self.inner.strong.store(1, Release)' ;;
            make-mut-release) statement='this.inner().strong.store(1, Release)' ;;
            make-mut-drop-guard) statement='mem::forget(guard)' ;;
        esac
        original_line=$(awk -v line="$statement" '/^    pub fn make_mut[(]/ { method=1 }
            method && index($0, line) { print NR; n++ }
            method && /^    }$/ { method=0 }
            END { exit (method || n != 1) }' original/arc.rs)
        grep -Fq "original/arc.rs:$original_line:" mutant-refinement.log
    fi
    (( vf_ok )) || continue
    printf '%s rejected by VeriFast and native refinement\n' "$name"
    ((++count))
done
printf 'VeriFast semantic rejections: %d/%d\n' "$verified_rejections" "$total"
printf 'Native refinement rejections: %d/%d\n' "$native_rejections" "$total"
printf 'Production mutations rejected by both checkers: %d/%d\n' "$count" "$total"
printf 'Production patches applied at their recorded lines: %d/%d\n' "$exact" "$total"
[[ $total == 20 && $count == "$total" && $exact == "$total" ]]
