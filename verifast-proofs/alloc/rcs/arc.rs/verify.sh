#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
proof_dir=$PWD
export RUSTUP_TOOLCHAIN=nightly-2026-09-25

build=$(mktemp -d)
build=$(cd -- "$build" && pwd -P)
trap 'rm -rf -- "$build"' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
cd -- "$build"
ln -s "$proof_dir/original" original
ln -s "$proof_dir/verified" refinement-input
mkdir verified
cp "$proof_dir"/verified/{lib.rs,arc.rs} verified/

bash "$proof_dir/prepare-verifier.sh" "$build"
RUSTC=${RUSTC:-$(rustup which --toolchain "$RUSTUP_TOOLCHAIN" rustc)}
pointer_spec=$(<pointer-spec)
rust_flags=$(<rust-flags)
rust_src=$("$RUSTC" --print sysroot)/lib/rustlib/src/rust/library
echo '0/4 Repository rustc variance and metadata'
repo_rustc=$(rustup which --toolchain nightly-2026-11-21 rustc)
mkdir nov
"$repo_rustc" --crate-type proc-macro safety.rs --out-dir nov
repo_src=$("$repo_rustc" --print sysroot)/lib/rustlib/src/rust/library
"$repo_rustc" --edition 2024 --crate-name alloc --crate-type rlib --cfg no_sync \
    --emit=metadata -Cmetadata=challenge27 "$repo_src/alloc/src/lib.rs" -o nov/liballoc.rmeta
for input in original verified; do
    "$repo_rustc" --edition 2024 --crate-type lib --crate-name lib -Cpanic=unwind \
        --emit=metadata --extern safety="nov/$("$repo_rustc" --crate-type proc-macro --print file-names safety.rs)" \
        --extern alloc=nov/liballoc.rmeta "$input/lib.rs" -o "nov/$input.rmeta"
    echo "$input/lib.rs metadata OK"
done

# Check every actual caller of the two private generic allocation methods with
# rustc. Only the parameter bounds change in this independent compile control.
mkdir copy-bounds
cp original/lib.rs copy-bounds/
awk '/^    unsafe fn (try_)?allocate_for_layout\($/ { method=1; methods++ }
     method && /^        (allocate|mem_to_arcinner): impl FnOnce\(/ { sub(/,$/, " + Copy,"); bounds++ }
     method && /^    \) ->/ { method=0 }
     { print }
     END {if (methods != 2 || bounds != 4 || method) exit 1}' original/arc.rs > copy-bounds/arc.rs
"$repo_rustc" --edition 2024 --crate-type lib --crate-name lib -Cpanic=unwind --emit=metadata \
    --extern safety="nov/$("$repo_rustc" --crate-type proc-macro --print file-names safety.rs)" \
    --extern alloc=nov/liballoc.rmeta copy-bounds/lib.rs -o nov/copy-bounds.rmeta
echo 'rustc verified Copy for both callbacks at every allocation-helper call'

# The MIR exporter erases the ManuallyDrop wrapper. Its derived Clone calls
# its single field's Clone, whose checked postcondition the private spec imports.
sed -n '/^#\[lang = "manually_drop"\]$/,/^}$/p' "$rust_src/core/src/mem/manually_drop.rs" > manually-drop
diff -u - manually-drop <<'RUST'
#[lang = "manually_drop"]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
#[rustc_pub_transparent]
pub struct ManuallyDrop<T: ?Sized> {
    value: T,
}
RUST
awk '
    /^type_pred_def .*\.clone_forwards_arc =/ {
        if ($0 != "type_pred_def for<T, A> <Arc<T, A>>.clone_forwards_arc = clone_forwards_arc::<T, A>;") bad=1
        instances++
    }
    /^type_pred_def .*\.arc_fresh_for_pin =/ {
        if ($0 != "type_pred_def for<T, A> <Arc<T, A>>.arc_fresh_for_pin = fresh_for_pin::<T, A>;") bad=1
        pin_instances++
    }
    /^    fn clone</ { arc = $0 == "    fn clone<\047a>(&\047a self) -> Arc<T, A>" }
    arc && /^    \/\*@ ens / {
        if (index($0, "[_](<Arc<T, A>>.arc_clone_post)(\047a, self, result)")) posts++
        arc=0
    }
    END { exit (bad || instances != 1 || posts != 1 || pin_instances != 1) }
' verified/arc.rs

# Bind the private layout rules to the projections of this single Rust type.
awk '/^type_pred_def .*\.arc_(tail|padding|words|prefix_layout) =/ {print}' verified/arc.rs > layout-projections
diff -u - layout-projections <<'GHOST'
type_pred_def for<T> <ArcInner<T>>.arc_tail = arc_tail::<T>;
type_pred_def for<T> <ArcInner<T>>.arc_padding = header_padding::<T>;
type_pred_def for<T> <ArcInner<T>>.arc_words = arc_words::<T>;
type_pred_def for<T> <ArcInner<T>>.arc_prefix_layout = arc_prefix_layout::<T>;
GHOST
# Match the concrete initializer consumed by the static registration proof.
for input in original verified; do
    awk '
        /^struct ArcInner<T: \?Sized> \{$/ { print prev; inside=1 }
        inside && !/^[[:space:]]*(\/\/.*)?$/ { print }
        inside && /^}$/ { inside=0 }
        { prev=$0 }
    ' "$input/arc.rs" > "$input.header"
    diff -u - "$input.header" <<'RUST'
#[repr(C, align(2))]
struct ArcInner<T: ?Sized> {
    strong: Atomic<usize>,
    weak: Atomic<usize>,
    data: T,
}
RUST
    # The Sync interpretation used in the proof depends on both tail bounds.
    for handle in Arc Weak UniqueArc; do
        grep -Fxq "unsafe impl<T: ?Sized + Sync + Send, A: Allocator + Send + Sync> Sync for $handle<T, A> {}" "$input/arc.rs"
    done
    grep -Fxq 'unsafe impl<T: ?Sized, A: StaticAllocator> PinSafePointer for Arc<T, A> {}' "$input/arc.rs"
    awk '
        /^    pub fn (try_)?pin_in\(data: T, alloc: A\)/ {
            if (getline != 1 || $0 != "    where" || getline != 1 || $0 != "        A: StaticAllocator,") bad=1
            bounds++
        }
        END { exit (bad || bounds != 2) }
    ' "$input/arc.rs"
    sed -n '/^static STATIC_INNER_SLICE:/,/^};$/p' "$input/arc.rs" > "$input.static"
    diff -u - "$input.static" <<'RUST'
static STATIC_INNER_SLICE: SliceArcInnerForStatic = SliceArcInnerForStatic {
    inner: ArcInner {
        strong: atomic::AtomicUsize::new(1),
        weak: atomic::AtomicUsize::new(1),
        data: [0],
    },
};
RUST
done
# Patch 02 encodes the rustc definition path in the nominal item's name.
# Bind the private callback rule to the same function whose contract is checked.
item_path='arc::Weak::<T, A>::upgrade::checked_increment'
item_hex=$(printf '%s' "$item_path" | od -An -v -tx1 | tr -d ' \n')
grep -Fxq "fix increment_type() -> *_ { nominal_item(alloc_block_\$fn_item\$$item_hex) }" verified/arc.rs
kani_module_start() {
    awk '/^#\[cfg\(kani\)\]$/ { guard=NR }
         /^mod verify \{$/ {
             if (NR != guard + 2 || previous != "#[unstable(feature = \"kani\", issue = \"none\")]") exit 1
             found++; print guard
         }
         { previous=$0 }
         END { if (found != 1) exit 1 }' "$1"
}

kani_start=$(kani_module_start verified/arc.rs)
head -n "$((kani_start - 1))" verified/arc.rs > proof.rs
# The copied Kani module is checked byte for byte at gate 3.
awk '
    FNR == 1 { pending = 0 }
    {
        if ((pending && $0 ~ /^[[:space:]]*\(/) ||
            $0 ~ /(^|[^[:alnum:]_])assume[[:space:]]*\(/) {
            print FILENAME ":" FNR ": proof contains an assumption" > "/dev/stderr"
            exit 1
        }
        if ($0 ~ /[^[:space:]]/) pending = $0 ~ /(^|[^[:alnum:]_])assume[[:space:]]*$/
    }
' proof.rs verified/lib.rs "$proof_dir/arc_atomics.rsspec" "$proof_dir/arc_static.rsspec"

if [[ ${1:-} == --diagnostics ]]; then
    shift
    (( $# > 0 )) || exit 2
    unwind_flags=(-ignore_unwind_paths)
    if [[ $# == 1 && $1 == cyclic-unwind ]]; then
        unwind_flags=()
        pos=$(awk '/^    pub fn new_cyclic_in<F>\(/ { print NR; found++ } END { exit (found != 1) }' verified/arc.rs)
        set -- "$pos"
    fi
    if [[ $# == 1 && $1 == uninit-drop-layout ]]; then
        pos=$(awk '/^fn arcinner_layout_for_value_layout\(/ {print NR; found++} END {exit found != 1}' verified/arc.rs)
        set -- "$pos"
    fi
    if [[ $# == 1 && $1 == new-zeroed-constructor ]]; then
        pos=$(awk '/^    pub fn new_zeroed\(\) ->/ {pos=NR; n++} END {if (n!=1) exit 1; print pos}' verified/arc.rs)
        set -- "$pos"
    fi
    if [[ $# == 1 && $1 == make-mut-guard ]]; then
        unwind_flags=()
        awk '
            /^    pub fn make_mut</ { outer=3; print; next }
            outer > 0 { outer--; print "//"; next }
            { print }
        ' verified/arc.rs > verified/arc.rs.guard && mv verified/arc.rs.guard verified/arc.rs
        pos=$(awk '/^                fn drop\(&mut self\)$/ {print NR; n++} END {exit n != 1}' verified/arc.rs)
        set -- "$pos"
    fi
    if [[ $# == 1 && $1 == make-mut-weak-read ]]; then
        pos=$(awk '/^lem prepare_suspended_weak_read[(]/ {print NR; n++} END {exit n != 1}' verified/arc.rs)
        set -- "$pos"
    fi
    if [[ $# == 1 && $1 == allocation-geometry ]]; then
        # Run this isolated layout obligation against the same translated types.
        # The diagnostic copy consists of the production proof and one ghost lemma.
        pos=$(($(wc -l < verified/arc.rs) + 2))
        cat >> verified/arc.rs <<'GEOMETRY'
/*@
lem sized_allocation_layout<T>(layout: std::alloc::Layout)
    req fits_inner_layout(std::alloc::Layout::new::<T>(), layout) == true;
    ens layout.size() == std::mem::size_of::<ArcInner<std::mem::MaybeUninit<T>>>();
{
    let p = 0 as *ArcInner<std::mem::MaybeUninit<T>>;
    let prefix = std::alloc::Layout::new::<ArcInner<()>>();
    close arc_tail::<std::mem::MaybeUninit<T>>()(p,typeid(std::mem::MaybeUninit<T>),&(*p).data as pointer);
    close arc_prefix_layout::<std::mem::MaybeUninit<T>>()(prefix);
    std::arc_sized_slot_layout::<ArcInner<std::mem::MaybeUninit<T>>,T>(p,&(*p).data,prefix);
    std::alloc::Layout_from_size_align_Layout_size_Layout_align(layout);
}
@*/
GEOMETRY
        set -- "$pos"
    fi
    if [[ $# == 1 && ! $1 =~ ^[0-9]+$ ]]; then
        req='thread_token(?t)'; ens='thread_token(t)'; unwind='thread_token(t)'
        case $1 in
            str-bytes) signature='    fn from(rc: Arc<str>) -> Self {' ;;
            into-array) signature='    pub fn into_array<const N: usize>(self) -> Result<Arc<[T; N], A>, Self> {' ;;
            try-from-array) signature='    fn try_from(boxed_slice: Arc<[T], A>) -> Result<Self, Self::Error> {' ;;
            *) exit 2 ;;
        esac
        awk -v sig="$signature" -v req="$req" -v ens="$ens" -v unwind="$unwind" '
            $0 == sig {
                print NR > "diagnostic-line"
                sub(/ \{$/, ""); print
                print "/*@ req " req "; @*/"
                print "/*@ ens " ens "; @*/"
                print "/*@ on_unwind_ens " unwind "; @*/"
                print "{"; count++; next
            }
            { print }
            END { if (count != 1) exit 1 }
        ' verified/arc.rs > diagnostic.rs
        mv diagnostic.rs verified/arc.rs
        set -- "$(<diagnostic-line)"
    fi
    status=0
    for line in "$@"; do
        [[ $line =~ ^[1-9][0-9]*$ ]] || exit 2
        echo "Focused diagnostic at verified/arc.rs:$line"
        if bin/verifast -extern_spec "$pointer_spec" -verbose 1 "${unwind_flags[@]}" -allow_ignore_ref_creation -allow_dead_code -focus "verified/arc.rs:$line" -skip_specless_fns \
                -rustc_args "$rust_flags" verified/lib.rs > focused.log 2>&1; then
            awk '
                /verified\/arc\.rs.*: Verifying function / {print; selected++}
                /Detected an inconsistency after axiom instantiations/ {print > "/dev/stderr"; inconsistent=1}
                /^0 errors found \([1-9][0-9]* statements verified\)/ {print; success++}
                END {if (!selected || success != 1 || inconsistent) exit 1}
            ' focused.log || status=1
        else
            status=1
            awk '/error:|Fatal error|panicked at|Failure\(/ {print; found=1} END {exit !found}' focused.log || tail -8 focused.log
        fi
    done
    exit "$status"
fi
verify_bodies() {
local coverage_status=0
# A directive applies to every reference creation on its physical line.
# Keep the call alone so projecting an atomic field still needs its own tag.
awk '
    BEGIN {
        expected["Arc::downgrade"] = 3; expected["Arc::is_unique"] = 3
        expected["Arc::deref"] = 1; expected["Arc::clone"] = 1
        expected["Weak::clone"] = 1; expected["Weak::upgrade"] = 1
        expected["Arc::clone_from_ref_in"] = 2
        clone_site["        let mut in_progress: UniqueArcUninit<T, A> = UniqueArcUninit::new/*@::<T,A,\047a>@*/(value, alloc); //~ignore_ref_creation"] = 1
        clone_site["            value.clone_to_uninit/*@::<T,\047a>@*/( //~ignore_ref_creation"] = 1
        expected["Arc::make_mut"] = 5
        make_mut_site["            size_of_val = core::mem::size_of_val/*@::<T, \047size>@*/(&**this); //~ignore_ref_creation"] = 1
        make_mut_site["                    &**this, //~ignore_ref_creation"] = 2
        make_mut_site["                guard_inner = this.inner/*@::<T, A, \047vg>@*/(); //~ignore_ref_creation"] = 1
        make_mut_site["                    copy_src = ptr::from_ref/*@::<\047vs, T>@*/(&**this).cast::<u8>(); //~ignore_ref_creation"] = 1
        expected["UniqueArcUninit::new"] = 3
        guard_site["        let layout = Layout::for_value/*@::<\047a,T>@*/(for_value); //~ignore_ref_creation"] = 1
        guard_site["                |mem| //~ignore_ref_creation"] = 1
        guard_site["                    mem.with_metadata_of(ptr::from_ref/*@::<\047vf_closure_capture0,T>@*/(for_value) as *const ArcInner<T>), //~ignore_ref_creation"] = 1
        expected["UniqueArc::into_arc"] = 1; expected["UniqueArcUninit::drop"] = 1
    }
    /^(unsafe )?impl/ {
        owner = $0 ~ / UniqueArcUninit</ ? "UniqueArcUninit" : ($0 ~ / UniqueArc</ ? "UniqueArc" : ($0 ~ / Weak</ ? "Weak" : ($0 ~ / Arc</ ? "Arc" : "")))
        method = ""
    }
    /^    (pub |const |unsafe )*fn / {
        nested = 0
        method = $0
        sub(/^.*fn /, "", method)
        sub(/[<(].*/, "", method)
    }
    /^        fn / { nested = 1 }
    /^        \}$/ { nested = 0 }
    /^    (pub |const |unsafe )*fn / { formed = 0 }
    /^            let strong = &\(\*packed\.ptr\.as_ptr\(\)\)\.strong;$/ { formed++ }
    /~ignore_ref_creation/ {
        seen[owner "::" method]++
        if (owner == "Arc" && method == "clone_from_ref_in" && !nested && $0 in clone_site) {
            if (++clone_seen[$0] != 1) invalid = 1
            next
        }
        if (owner == "Arc" && method == "make_mut" && !nested && $0 in make_mut_site) {
            if (++make_mut_seen[$0] > make_mut_site[$0]) invalid = 1
            next
        }
        if (owner == "UniqueArcUninit" && method == "new" && !nested && $0 in guard_site) {
            if (++guard_seen[$0] != 1) invalid = 1
            next
        }
        if (owner == "UniqueArc" && method == "into_arc" && !nested &&
                $0 == "            strong.store(1, Release); //~ignore_ref_creation" && formed == 1) next
        if (owner == "UniqueArcUninit" && method == "drop" && !nested &&
                $0 == "            self.alloc.take().unwrap().deallocate( //~ignore_ref_creation") next
        receiver = ""
        if (owner == "Arc" && (method == "downgrade" || method == "is_unique")) receiver = "this"
        if (owner == "Arc" && (method == "deref" || method == "clone")) receiver = "self"
        if (owner == "Weak" && (method == "clone" || method == "upgrade")) receiver = "self"
        line = $0
        sub(/^[[:space:]]*/, "", line)
        sub(/\/\*@::<T, A, \047a>@\*\//, "", line)
        if (nested || !receiver || line != "let inner = " receiver ".inner(); //~ignore_ref_creation") {
            printf "Unexpected reference-creation directive at %s:%d\n", FILENAME, FNR > "/dev/stderr"
            invalid = 1
        }
    }
    END {
        for (name in expected) if (seen[name] != expected[name]) {
            printf "Expected %d reference-creation directives in %s, found %d\n", expected[name], name, seen[name] > "/dev/stderr"
            invalid = 1
        }
        for (site in make_mut_site) if (make_mut_seen[site] != make_mut_site[site]) {
            printf "Expected %d make_mut directive(s) for %s, found %d\n", make_mut_site[site], site, make_mut_seen[site] > "/dev/stderr"
            invalid = 1
        }
        exit invalid
    }
' verified/arc.rs || return 1
echo 'Audited all 22 reference-creation directives (13 receivers, 3 guard metadata reborrows, 2 clone source reborrows, 4 make_mut deref reborrows)'
local vf=(bin/verifast -extern_spec "$pointer_spec" -verbose 1 -ignore_unwind_paths -allow_ignore_ref_creation -skip_specless_fns -rustc_args "$rust_flags")
if ! "${vf[@]}" verified/lib.rs > verifast.log 2>&1; then
    # 26.10 reports unreachable debug_assert! expansion arms after checking all
    # bodies. Reject project dead code before requesting the statement total.
    # The equal layouts in initialize_arcinner make assert_eq!'s failure arm unreachable.
    awk 'NR == 48 { kind = ($0 == "                    let kind = $crate::panicking::AssertKind::Eq;") }
         NR == 52 { fail = ($0 == "                    $crate::panicking::assert_failed(kind, &*left_val, &*right_val, $crate::option::Option::None);") }
         END { exit !(kind && fail) }' "$rust_src/core/src/macros/mod.rs" || return 1
    if ! awk -v core="$rust_src/core/src/" '
        /: dead code$/ {
            if (index($0, core "panic.rs(61,") == 1 || index($0, core "macros/mod.rs(292,") == 1 ||
                index($0, core "macros/mod.rs(48,") == 1 || index($0, core "macros/mod.rs(52,") == 1 ||
                index($0, core "macros/mod.rs(293,") == 1 || index($0, core "macros/mod.rs(61,") == 1 ||
                index($0, core "macros/mod.rs(65,") == 1 || index($0, core "macros/mod.rs(322,") == 1) macros++
            else { print > "/dev/stderr"; bad=1 }
        }
        /error:|Fatal error|Detected an inconsistency after axiom instantiations/ { print > "/dev/stderr"; bad=1 }
        END { exit (!macros || bad) }
    ' verifast.log; then
        tail -10 verifast.log >&2
        return 1
    fi
    "${vf[@]}" -allow_dead_code verified/lib.rs > verifast.log 2>&1 || { tail -20 verifast.log >&2; return 1; }
fi
awk '
    /Detected an inconsistency after axiom instantiations/ { print > "/dev/stderr"; inconsistent = 1 }
    /^0 errors found \([1-9][0-9]* statements verified\)/ { print; verified++ }
    END { if (inconsistent || verified != 1) exit 1 }
' verifast.log || return 1

# The sentinel test is the crate-private helper imported by Weak::inner.
if ! grep -Eq "verified/lib\\.rs\\([0-9]+,.*: Verifying function 'rc::is_dangling'" verifast.log; then
    echo 'Missing verified body: rc::is_dangling' >&2
    return 1
fi

if ! grep -Eq "verified/arc\.rs\([0-9]+,.*: Verifying function 'arc::drop_with_weak__VeriFast_wrapper'" verifast.log; then
    echo 'Missing verified body: drop_with_weak wrapper' >&2
    return 1
fi
echo 'Verified rc::is_dangling and drop_with_weak wrapper'
# The bundled RustBelt lemmas also contribute to the statement count.
# Match function-entry events to actual Rust signatures in the verified file.
awk '
    NR == FNR {
        if ($0 ~ /^[[:space:]]*lem[[:space:]]+[[:alnum:]_]+/) {
            name = $0
            sub(/^[[:space:]]*lem[[:space:]]+/, "", name)
            if (name ~ /^Arc<T, A>::make_mut::Guard_/) sub(/^Arc<T, A>::make_mut::/, "", name)
            sub(/[^[:alnum:]_].*/, "", name)
            lemma[FNR] = name
        }
        if ($0 ~ /^(unsafe )?impl/) {
            owner = $0 ~ / UniqueArcUninit</ ? "UniqueArcUninit" : ($0 ~ / UniqueArc</ ? "UniqueArc" : ($0 ~ / Weak</ ? "Weak" : ($0 ~ / Arc</ ? "Arc" : "")))
            if ($0 ~ /^impl<T> From<T> for Arc<T>/) owner = "Arc::FromValue"
            if ($0 == "impl<T: Default> Default for Arc<T> {") owner = "Arc<T>"
        }
        if ($0 == "                fn drop(&mut self)") method[FNR] = "Arc::make_mut::Guard::drop"
        if ($0 ~ /^fn arcinner_layout_for_value_layout\(/) method[FNR] = "arcinner_layout_for_value_layout"
        if ($0 ~ /^    (pub |const |unsafe )*fn [a-z_]+(<[^>]*>)?\(/ || $0 ~ /^        fn checked_increment\(/) {
            name = $0
            sub(/^.*fn /, "", name)
            sub(/[<(].*/, "", name)
            label = owner "::" name
            if (name == "assume_init" && $0 ~ /-> Arc<T, A>/) label = "Arc<MaybeUninit<T>>::assume_init"
            if (name == "assume_init" && $0 ~ /-> Arc<\[T\], A>/) label = "Arc<[MaybeUninit<T>]>::assume_init"
            method[FNR] = label
        }
        next
    }
    /verified\/arc\.rs\([0-9]+,.*: Verifying function / {
        pos = $0
        sub(/^.*verified\/arc\.rs\(/, "", pos)
        sub(/,.*/, "", pos)
        seen[method[pos]] = 1
        body_line[method[pos]] = pos
        if (pos in lemma) entered[pos] = 1
    }
    END {
        for (pos in lemma) if (!(pos in entered)) {
            print "Missing verified lemma body: " lemma[pos] " at line " pos > "/dev/stderr"
            missing = 1
        }
        print "Verified project ghost lemmas:", length(entered) "/" length(lemma)
        group_a = "Arc::new_cyclic Arc<[MaybeUninit<T>]>::assume_init UniqueArc::new UniqueArc::new_in UniqueArc::into_arc UniqueArc::downgrade UniqueArc::deref UniqueArc::deref_mut UniqueArc::drop UniqueArcUninit::data_ptr UniqueArcUninit::drop Arc::initialize_arcinner"
        group_a = group_a " Arc::try_new Arc::try_new_in Arc::pin Arc::pin_in Arc::try_pin Arc::try_pin_in Arc<T>::default"
        group_a = group_a " arcinner_layout_for_value_layout Arc::from_ptr UniqueArcUninit::into_arc Arc::allocate_for_layout Arc::try_allocate_for_layout"
        group_a = group_a " Arc::new_uninit Arc::new_zeroed Arc::try_new_uninit Arc::try_new_zeroed Arc::allocate_for_slice Arc::allocate_for_slice_in Arc::new_uninit_slice Arc::new_zeroed_slice"
        group_a = group_a " Arc::new_uninit_in Arc::new_zeroed_in Arc::try_new_uninit_in Arc::try_new_zeroed_in Arc::new_uninit_slice_in Arc::new_zeroed_slice_in UniqueArcUninit::new Arc::clone_from_ref_in Arc::make_mut::Guard::drop"
        n = split("Arc::new Arc::new_in Arc::new_cyclic_in Arc::inner Arc::deref Arc::clone Arc::drop Arc::drop_slow Arc::downgrade Weak::new Weak::new_in Weak::inner Weak::clone Weak::upgrade Weak::drop Arc::is_unique Arc::get_mut Arc::make_mut Arc::try_unwrap Arc::into_inner Weak::checked_increment Arc::FromValue::from Arc::from_inner Arc::from_inner_in Arc::from_ptr_in Arc::into_inner_with_allocator Arc::get_mut_unchecked " \
                  "Arc<MaybeUninit<T>>::assume_init Arc::into_raw Arc::into_raw_with_allocator Arc::from_raw Arc::from_raw_in Arc::increment_strong_count Arc::increment_strong_count_in Arc::decrement_strong_count Arc::decrement_strong_count_in " \
                  "Weak::into_raw Weak::into_raw_with_allocator Weak::from_raw Weak::from_raw_in " group_a, targets)
        for (i = 1; i <= n; i++) if (!(targets[i] in seen)) {
            print "Missing verified body: " targets[i] > "/dev/stderr"; missing = 1
        } else {
            verified_targets++
            print "Verified body " targets[i]
        }
        for (i = 1; i <= 2; i++) {
            helper = (i == 1 ? "Arc::as_ptr" : "Weak::as_ptr")
            if (!(helper in seen)) { print "Missing verified projection: " helper > "/dev/stderr"; missing = 1 }
        }
        print "Verified target bodies:", (verified_targets + 0) "/" n
        m = split(group_a, group_targets)
        for (i = 1; i <= m; i++) if (group_targets[i] in body_line) {
            print body_line[group_targets[i]], group_targets[i] > "group-a-unwind"
        }
        exit missing
    }
' verified/arc.rs verifast.log || coverage_status=1
grep -Eq "verified/arc\.rs\([0-9]+,.*: Verifying function 'arc::arcinner_layout_for_value_layout::\{closure#0\}'" verifast.log || { echo 'Missing verified capacity-overflow closure' >&2; return 1; }
local callable closure_file closure_line
for callable in 'Arc::<T>::new_uninit::{closure#0}' 'Arc::<T>::new_zeroed::{closure#0}' \
                'Arc::<T>::try_new_uninit::{closure#0}' 'Arc::<T>::try_new_zeroed::{closure#0}' \
                'Arc::<[T]>::new_zeroed_slice::{closure#0}' 'Arc::<[T]>::allocate_for_slice::{closure#0}' \
                'Arc::<T, A>::new_uninit_in::{closure#0}' 'Arc::<T, A>::new_zeroed_in::{closure#0}' \
                'Arc::<T, A>::try_new_uninit_in::{closure#0}' 'Arc::<T, A>::try_new_zeroed_in::{closure#0}' \
                'Arc::<[T], A>::new_zeroed_slice_in::{closure#0}' 'Arc::<[T], A>::allocate_for_slice_in::{closure#0}' \
                'UniqueArcUninit::<T, A>::new::{closure#0}' 'Arc::<[T]>::new_zeroed_slice::{closure#1}' \
                'Arc::<[T], A>::new_zeroed_slice_in::{closure#1}' 'Arc::<[T]>::allocate_for_slice::{closure#1}' \
                'Arc::<[T], A>::allocate_for_slice_in::{closure#1}' 'UniqueArcUninit::<T, A>::new::{closure#1}'; do
    closure_file=$(grep -F ": Verifying function 'arc::${callable}'" verifast.log) || return 1
    closure_line=$(sed -n 's/^.*verified\/arc\.rs(\([0-9][0-9]*\),.*/\1/p' <<< "$closure_file")
    [[ $closure_line =~ ^[0-9]+$ ]] || return 1
    # The marker is on the following line. Its span enters both the original
    # MIR closure and the generated forwarding proof when unwind is enabled.
    local marker=$((closure_line + 1))
    sed -n "${marker}p" verified/arc.rs | grep -Fq 'fn_once std::ops::OnceContract(' || return 1
    bin/verifast -extern_spec "$pointer_spec" -verbose 1 -allow_ignore_ref_creation -allow_dead_code -skip_specless_fns \
        -focus "verified/arc.rs:$marker" -rustc_args "$rust_flags" verified/lib.rs > allocation-unwind.log 2>&1 || { grep -m1 -A6 -E 'error:|Fatal error:' allocation-unwind.log >&2 || tail -16 allocation-unwind.log >&2; return 1; }
    grep -Fq ": Verifying function 'arc::${callable}'" allocation-unwind.log || return 1
    grep -Eq "verified/arc\.rs\($marker,.*Verifying function '\\\$closure\\\$[[:xdigit:]]+\\\$check'" allocation-unwind.log || return 1
    awk -v name="$callable" '/Detected an inconsistency after axiom instantiations/ { bad=1 }
        /^0 errors found \([1-9][0-9]* statements verified\)/ { print name " with unwind: " $0; ok++ }
        END { exit (bad || ok != 1) }' allocation-unwind.log || return 1
done
for helper in data_offset data_offset_alignment; do
    grep -Eq "verified/arc\\.rs\\([0-9]+,.*: Verifying function 'arc::${helper}'" verifast.log || { echo "Missing verified helper: $helper" >&2; return 1; }
done
local pos target focus_dir
while read -r pos target; do
    focus_dir=verified
    if [[ $target == Arc::make_mut::Guard::drop ]]; then
        # Guard::drop is lexically nested inside Arc::make_mut; isolate the
        # nested destructor so -focus checks Guard::drop with unwind enabled
        # without re-entering the enclosing make_mut body (verified above).
        mkdir -p guard-unwind
        cp verified/lib.rs guard-unwind/lib.rs
        awk '
            /^    pub fn make_mut</ { outer=3; print; next }
            outer > 0 { outer--; print "//"; next }
            { print }
        ' verified/arc.rs > guard-unwind/arc.rs
        focus_dir=guard-unwind
    fi
    bin/verifast -extern_spec "$pointer_spec" -verbose 1 -allow_ignore_ref_creation -allow_dead_code -skip_specless_fns \
        -focus "$focus_dir/arc.rs:$pos" -rustc_args "$rust_flags" "$focus_dir/lib.rs" > unwind.log 2>&1 || { grep -m1 -A6 -E 'error:|Fatal error:' unwind.log >&2 || tail -16 unwind.log >&2; return 1; }
    awk -v pos="$pos" -v target="$target" -v dir="$focus_dir" '
        index($0, dir "/arc.rs(" pos ",") && /: Verifying function / { body++ }
        /Detected an inconsistency after axiom instantiations/ { bad=1 }
        /^0 errors found \([1-9][0-9]* statements verified\)/ { print target " with unwind: " $0; success++ }
        END { exit (!body || success != 1 || bad) }
    ' unwind.log || return 1
done < group-a-unwind
return "$coverage_status"
}

verify_mutation_controls() {
    local change line expected entry unwind_flags
    mkdir -p mutation-case
    cp verified/lib.rs mutation-case/lib.rs
    for change in zero overflow item partial-owner relaxed-unique replay invalid-payload lost-raw-count shared-pin clone-unwind; do
        awk -v mode="$change" '
            /^    pub fn pin\(data: T\)/ { pin = 1 }
            /^    }$/ { pin = 0 }
            pin && mode == "shared-pin" && /fresh_global_arc\(t, arc\)/ {
                print "        /*@ let h = share_new_global(t, arc); @*/"
                print "        /*@ into_arc_owner(t, arc, h); @*/"; edits++; next
            }
            /^        fn checked_increment\(/ { callback = 1 }
            callback && mode == "zero" && /if n == 0 \{/ { sub(/n == 0/, "n == 1"); edits++ }
            callback && mode == "overflow" && /if n > MAX_REFCOUNT \{/ { sub(/n > MAX_REFCOUNT/, "n >= MAX_REFCOUNT"); edits++ }
            callback && /^        }$/ { callback = 0 }
            mode == "item" && /let update = fields.strong.try_update\(/ {
                print "        fn other_increment(n: usize) -> Option<usize> { Some(n) }"
                sub(/checked_increment\)/, "other_increment)"); edits++
            }
            mode == "partial-owner" && /let query = name_owner_query\(/ {
                print "        /*@ leak [1/2]held_count(h, true)(); @*/"; edits++
            }
            mode == "relaxed-unique" && /let observed = locked_header.strong.load\(Acquire\)/ {
                sub(/load\(Acquire\)/, "load(Relaxed)"); edits++
            }
            mode == "replay" && /std::sync::atomic::finish_owner_read\(t, id, gen, sp, wp\);/ {
                print; edits++
            }
            mode == "invalid-payload" && /header\.data\.inner\(\) == some\(\?value\)/ {
                edits += sub(/ &\*& <T>\.own\(t, value\)/, "")
            }
            mode == "lost-raw-count" && /open raw_count::<T>\(t, ptr, true, aid\)/ { recovering=1 }
            recovering && /open exists::<header_ticket>\(\?h\)/ {
                print; print "        /*@ leak held_count(h, true)(); @*/"; edits++; recovering=0; next
            }
            mode == "clone-unwind" && /std::ptr::restore_before_drop\(true\)/ {
                sub(/true/, "false"); edits++
            }
            { print }
            END { if (edits != (mode == "clone-unwind" ? 2 : 1)) exit 1 }
        ' verified/arc.rs > mutation-case/arc.rs || return 1
        case $change in
            zero|overflow|item) entry='^        fn checked_increment[(]' ;;
            partial-owner) entry='^    pub fn get_mut<' ;;
            relaxed-unique) entry='^    pub fn is_unique<' ;;
            replay) entry='^lem unpublish_owner<' ;;
            invalid-payload) entry='^    pub unsafe fn assume_init[(]self[)] -> Arc<T, A>' ;;
            lost-raw-count) entry='open raw_count::<T>[(]t, ptr, true, aid[)]' ;;
            clone-unwind) entry='^    pub fn clone_from_ref_in<' ;;
            shared-pin) entry='^    pub fn pin[(]data: T[)]' ;;
        esac
        line=$(awk -v entry="$entry" '$0 ~ entry {print NR; found++} END {exit (found != 1)}' mutation-case/arc.rs) || return 1
        unwind_flags=(-ignore_unwind_paths)
        if [[ $change == clone-unwind ]]; then unwind_flags=(); fi
        if bin/verifast -extern_spec "$pointer_spec" "${unwind_flags[@]}" -allow_ignore_ref_creation -skip_specless_fns -allow_dead_code \
                -focus "mutation-case/arc.rs:$line" -rustc_args "$rust_flags" mutation-case/lib.rs > mutation-case.log 2>&1; then
            echo "Accepted incorrect Arc mutation ($change)" >&2
            return 1
        fi
        case $change in
            zero) expected='error: Cannot prove condition. (Cannot prove std::sync::atomic::checked_increment_returns' ;;
            overflow) expected='error: Assertion might not hold. (Cannot prove 9223372036854775807 < n.)' ;;
            item) expected='error: No matching heap chunks: std::sync::atomic::update_callback<$fn_item$' ;;
            partial-owner) expected='No matching heap chunks: arc::held_count' ;;
            relaxed-unique) expected=' = std::sync::atomic::Observe.)' ;;
            replay) expected='No matching heap chunks: std::sync::atomic::owner_read' ;;
            invalid-payload) expected='No matching heap chunks: own(T_typeid)' ;;
            lost-raw-count) expected='No matching heap chunks: arc::held_count(h, true)()' ;;
            shared-pin) expected='No matching heap chunks: arc::fresh_arc' ;;
            clone-unwind) expected='arc_trivial_drop(arc::UniqueArcUninit_type_info' ;;
        esac
        grep -Fq "$expected" mutation-case.log || { cat mutation-case.log >&2; return 1; }
        echo "Rejected Arc mutation ($change)"
    done
}

verify_heap_borrow_control() {
    local line
    mkdir -p heap-case
    cp verified/lib.rs heap-case/lib.rs
    cp verified/arc.rs heap-case/arc.rs
    awk '/^\/\/ Heap and make_mut caller proofs$/ { found++ } found { print } END { exit (found != 1) }' \
        "$proof_dir/tests/arc-callers.rs" >> heap-case/arc.rs || return 1
    local label target flags=(-extern_spec "$pointer_spec" -verbose 1 -allow_ignore_ref_creation -skip_specless_fns -allow_dead_code)
    for target in prepare_narrowed_arc_none_origin check_heap_write_and_republish check_cloned_arc check_fresh_mut check_get_mut_unchecked_lifetime_write check_guard_write; do
        line=$(awk -v fn="$target" '$0 ~ "^(unsafe fn|lem) " fn "[(<]" {print NR; found++} END {exit found != 1}' heap-case/arc.rs) || return 1
        case $target in
            prepare_narrowed_arc_none_origin) label='Cross-lifetime narrowed-owner setup lemma' ;;
            check_heap_write_and_republish) label='Heap write and republication' ;;
            check_cloned_arc) label='Clone with private payload' ;;
            check_fresh_mut) label='Borrow cloned payload with get_mut_unchecked' ;;
            check_get_mut_unchecked_lifetime_write) label='Write matching lifetime through get_mut_unchecked' ;;
            check_guard_write) label='Guard write and into_arc' ;;
        esac
        bin/verifast "${flags[@]}" -focus "heap-case/arc.rs:$line" -rustc_args "$rust_flags --cfg arc_heap_proof" heap-case/lib.rs > heap-case.log 2>&1 || {
            grep -m1 -A6 -E 'error:|Fatal error:' heap-case.log >&2 || tail -16 heap-case.log >&2
            return 1
        }
        awk -v entry="heap-case/arc.rs($line," -v target="$target" -v label="$label" '
            index($0, entry) && /Verifying function / && index($0, target) { seen=1 }
            /Detected an inconsistency after axiom instantiations/ { bad=1 }
            /^0 errors found \([1-9][0-9]* statements verified\)/ { print label ":", $0; ok++ }
            END { exit (!seen || bad || ok != 1) }
        ' heap-case.log || return 1
    done
    if bin/verifast "${flags[@]}" -focus "heap-case/arc.rs:$line" -rustc_args "$rust_flags --cfg arc_heap_proof --cfg arc_skip_guard_write" heap-case/lib.rs > heap-case.log 2>&1; then
        echo 'Accepted into_arc without initializing the guard tail' >&2
        return 1
    fi
    grep -Fq "is not an instance of constructor 'none'" heap-case.log && grep -Fq 'close_full_borrow_content::<T>(t, data)' heap-case.log || { cat heap-case.log >&2; return 1; }
    echo 'Rejected into_arc without initializing the guard tail'

    line=$(awk '$0 ~ "^unsafe fn check_get_mut_unchecked_lifetime_write[(<]" {print NR; found++} END {exit found != 1}' heap-case/arc.rs) || return 1
    if bin/verifast "${flags[@]}" -focus "heap-case/arc.rs:$line" -rustc_args "$rust_flags --cfg arc_heap_proof --cfg arc_shorter_lifetime_write" heap-case/lib.rs > heap-case.log 2>&1; then
        echo 'Accepted shorter-lifetime write through get_mut_unchecked' >&2
        return 1
    fi
    grep -Fq "No matching heap chunks: own(ref_typeid('long_typeid, uint32_t_typeid))(t, val)" heap-case.log || { cat heap-case.log >&2; return 1; }
    echo 'Rejected shorter-lifetime write through get_mut_unchecked'

    for target in check_get_mut_unchecked_active_weak check_get_mut_unchecked_cross_lifetime_weak check_get_mut_unchecked_cross_lifetime_clone; do
        line=$(awk -v fn="$target" '$0 ~ "^unsafe fn " fn "[(<]" {print NR; found++} END {exit found != 1}' heap-case/arc.rs) || return 1
        if bin/verifast "${flags[@]}" -focus "heap-case/arc.rs:$line" -rustc_args "$rust_flags --cfg arc_heap_proof" heap-case/lib.rs > heap-case.log 2>&1; then
            echo "Accepted aliased get_mut_unchecked ($target)" >&2
            return 1
        fi
        grep -Fq 'No matching heap chunks: full_borrow(lft_of(' heap-case.log && grep -Fq 'full_borrow(k, (<T>.full_borrow_content)(t, &(*ptr.as_ptr()).data));' heap-case.log || { cat heap-case.log >&2; return 1; }
        echo "Rejected aliased get_mut_unchecked ($target)"
    done
}

echo '1/4 VeriFast'
status=0
verify_bodies || status=$?
echo '2/4 Native refinement-checker'
if bin/refinement-checker --rustc-args "$rust_flags" original/lib.rs refinement-input/lib.rs > refinement.log 2>&1; then
    awk '$0 == "No refinement errors found" { print; ok = 1 } END { exit !ok }' refinement.log || status=1
else
    status=1
    cat refinement.log >&2
fi
echo '3/4 Production source diff'
(cd -- "$proof_dir" && diff -u original/arc.rs ../../../../library/alloc/src/rcs/arc.rs) || exit 1
echo 'Production source diff exit 0'
for input in original verified; do
    start=$(kani_module_start "$input/arc.rs")
    tail -n "+$start" "$input/arc.rs" > "$input.kani"
done
diff -u original.kani verified.kani
echo "Inline Kani module byte comparison exit 0 ($(wc -c < original.kani) bytes)"
verify_mutation_controls || status=$?
verify_heap_borrow_control || status=$?
bash "$proof_dir/tests/controls.sh" "$build/bin" "$repo_rustc" || status=1

exit "$status"
