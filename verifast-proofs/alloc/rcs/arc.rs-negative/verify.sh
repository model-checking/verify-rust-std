#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
proof=$here/../arc.rs

apply_mutation() {
    local name=$1 src=$2 dst=$3
    awk -v name="$name" '
        /^(unsafe )?impl/ {
            if ($0 ~ /Drop for Arc</) ctx = "arc_drop"
            else if ($0 ~ /Drop for Weak</) ctx = "weak_drop"
            else if ($0 ~ /Drop for UniqueArcUninit</) ctx = "uninit_drop"
            else ctx = ""
            fn_name = ""
        }
        /^fn arcinner_layout_for_value_layout\(/ { ctx = ""; fn_name = "layout" }
        /^    (pub |const |unsafe )*fn / { fn_name = "" }
        /^    pub fn new_zeroed\(\) -> Arc<mem::MaybeUninit<T>>/ { fn_name = "new_zeroed" }
        /^    pub fn new_zeroed_slice\(len: usize\) -> Arc<\[mem::MaybeUninit<T>\]>/ { fn_name = "new_zeroed_slice" }
        /^    pub fn new_cyclic_in<F>\(/ { fn_name = "new_cyclic_in" }
        /^    pub fn try_unwrap\(/ { fn_name = "try_unwrap" }
        /^    pub fn into_inner\(/ { fn_name = "into_inner" }
        /^    pub unsafe fn assume_init\(self\) -> Arc<T, A>/ { fn_name = "assume_init_sized" }
        /^    pub unsafe fn assume_init\(self\) -> Arc<\[T\], A>/ { fn_name = "assume_init_slice" }
        /^    unsafe fn initialize_arcinner\(/ { fn_name = "initialize_arcinner" }
        /^    pub fn make_mut</ { fn_name = "make_mut" }
        /^    pub fn is_unique</ { fn_name = "is_unique" }
        /^    pub fn into_arc\(this: Self\) -> Arc<T, A>/ { fn_name = "unique_into_arc" }
        /^        fn checked_increment\(n: usize\) -> Option<usize>/ { fn_name = "checked_increment" }
        /^    fn drop\(&mut self\)/ { fn_name = ctx }

        name == "arc-drop-acquire" && fn_name == "arc_drop" && $0 == "        acquire!(self.inner().strong);" {
            edits++; next
        }
        name == "arc-drop-release" && fn_name == "arc_drop" && prev == "            } @*/" && $0 == "            Release" {
            print "            Relaxed"; edits++; prev = $0; next
        }
        name == "assume-init-clear" && fn_name == "assume_init_sized" && prev == "        /*@ open_points_to(p); @*/" && $0 == "        // ignore-tidy-undocumented-unsafe" {
            print "        unsafe { ptr::write(&raw mut (*ptr.as_ptr()).data, mem::MaybeUninit::uninit()) };"
            edits++
        }
        name == "initialize-strong-zero" && fn_name == "initialize_arcinner" && $0 == "            (&raw mut (*inner).strong).write(atomic::AtomicUsize::new(1));" {
            print "            (&raw mut (*inner).strong).write(atomic::AtomicUsize::new(0));"; edits++; prev = $0; next
        }
        name == "into-inner-acquire" && fn_name == "into_inner" && $0 == "        acquire!(slot.inner().strong);" {
            edits++; next
        }
        name == "layout-no-padding" && fn_name == "layout" && $0 == "        .pad_to_align()" {
            edits++; next
        }
        name == "make-mut-acquire" && fn_name == "make_mut" && prev ~ /prepare_make_mut_cas::/ && $0 == "                Acquire" {
            print "                Relaxed"; edits++; prev = $0; next
        }
        name == "make-mut-drop-guard" && fn_name == "make_mut" && $0 == "                mem::forget(guard);" {
            print "                mem::drop(guard);"; edits++; prev = $0; next
        }
        name == "make-mut-guard-release" && fn_name == "make_mut" && $0 == "                    self.inner.strong.store(1, Release);" {
            print "                    self.inner.strong.store(1, Relaxed);"; edits++; prev = $0; next
        }
        name == "make-mut-release" && fn_name == "make_mut" && prev ~ /prepare_make_mut_sole_restore::/ && $0 == "                Release" {
            print "                Relaxed"; edits++; prev = $0; next
        }
        name == "new-cyclic-release" && fn_name == "new_cyclic_in" && prev == "                /*@ prepare_builder_store(t, p, h, word); @*/" && $0 == "                Release" {
            print "                Relaxed"; edits++; prev = $0; next
        }
        name == "new-zeroed-allocate" && fn_name == "new_zeroed" && $0 == "                    Global.allocate_zeroed(layout)," {
            print "                    Global.allocate(layout),"; edits++; prev = $0; next
        }
        name == "slice-assume-init-clear" && fn_name == "assume_init_slice" && $0 == "        /*@ init_slice_header::<T>(p, sp, wp); @*/" {
            print "        /*@ open exists::<list<T>>(values); @*/"
            print "        /*@ open unique_heap_header::<[std::mem::MaybeUninit<T>]>(p, sp, wp); @*/"
            print "        let raw = unsafe { &raw mut (*ptr.as_ptr()).data };"
            print "        /*@ close unique_heap_header::<[std::mem::MaybeUninit<T>]>(p, sp, wp); @*/"
            print "        if raw.len() != 0 {"
            print "            /*@ open initialized_slots(t, strip_pointer_metadata(&(*p).data as pointer) as *std::mem::MaybeUninit<T>, values); @*/"
            print "            unsafe { ptr::write(raw as *mut mem::MaybeUninit<T>, mem::MaybeUninit::uninit()) };"
            print "            /*@ close initialized_slots(t, strip_pointer_metadata(&(*p).data as pointer) as *std::mem::MaybeUninit<T>, values); @*/"
            print "        }"
            print "        /*@ close exists::<list<T>>(values); @*/"
            edits++
        }
        name == "slice-length-xor" && fn_name == "new_zeroed_slice" && $0 == "                    mem.cast::<T>().cast_slice(len) as *mut ArcInner<[mem::MaybeUninit<T>]>," {
            print "                    mem.cast::<T>().cast_slice(len ^ 1) as *mut ArcInner<[mem::MaybeUninit<T>]>,"; edits++; prev = $0; next
        }
        name == "try-unwrap-acquire" && fn_name == "try_unwrap" && $0 == "        acquire!(this.inner().strong);" {
            edits++; next
        }
        name == "uninit-drop-layout" && fn_name == "uninit_drop" && $0 == "                arcinner_layout_for_value_layout(self.layout_for_value)," {
            print "                self.layout_for_value,"; edits++; prev = $0; next
        }
        name == "unique-acquire" && fn_name == "is_unique" && $0 == "            let observed = locked_header.strong.load(Acquire);" {
            print "            let observed = locked_header.strong.load(Relaxed);"; edits++; prev = $0; next
        }
        name == "unique-arc-into-arc-release" && fn_name == "unique_into_arc" && $0 == "            strong.store(1, Release); //~ignore_ref_creation" {
            print "            strong.store(1, Relaxed); //~ignore_ref_creation"; edits++; prev = $0; next
        }
        name == "upgrade-zero" && fn_name == "checked_increment" && $0 == "            if n == 0 {" {
            skip = 3; edits++; prev = $0; next
        }
        skip > 0 { skip--; prev = $0; next }
        name == "weak-drop-acquire" && fn_name == "weak_drop" && $0 == "                acquire!(inner.weak);" {
            edits++; next
        }
        { print; prev = $0 }
        END {
            if (edits != 1 || skip != 0) {
                printf "Mutation %s matched %d site(s) (expected 1)\n", name, edits > "/dev/stderr"
                exit 1
            }
        }
    ' "$src" > "$dst"
}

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

mutations=(
    arc-drop-acquire
    arc-drop-release
    assume-init-clear
    initialize-strong-zero
    into-inner-acquire
    layout-no-padding
    make-mut-acquire
    make-mut-drop-guard
    make-mut-guard-release
    make-mut-release
    new-cyclic-release
    new-zeroed-allocate
    slice-assume-init-clear
    slice-length-xor
    try-unwrap-acquire
    uninit-drop-layout
    unique-acquire
    unique-arc-into-arc-release
    upgrade-zero
    weak-drop-acquire
)

total=0
count=0
exact=0
verified_rejections=0
native_rejections=0
for name in "${mutations[@]}"; do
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
    apply_mutation "$name" "$proof/verified/arc.rs" input/arc.rs
    ((++exact))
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
printf 'Exact single-site production mutations applied: %d/%d\n' "$exact" "$total"
[[ $total == 20 && $count == "$total" && $exact == "$total" ]]
