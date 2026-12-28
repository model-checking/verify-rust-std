# Sourced by verify.sh.
export VFVERSION=26.10
export LC_ALL=C
positive=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
alloc_src=$positive/../../../../../library/alloc/src
stock_vf=${VFTOOLCHAINS:-$HOME/.verifast/toolchains}/verifast-$VFVERSION
nightly=nightly-2026-09-25

annotated_sources=(
    raw_vec/mod.rs
    collections/vec_deque/mod.rs
    collections/vec_deque/drain.rs
    collections/vec_deque/iter.rs
    collections/vec_deque/iter_mut.rs
)

passthrough_sources=(
    collections/vec_deque/extract_if.rs
    collections/vec_deque/into_iter.rs
    collections/vec_deque/macros.rs
    collections/vec_deque/spec_extend.rs
    collections/vec_deque/spec_from_iter.rs
    collections/vec_deque/splice.rs
    collections/vec_deque/tests.rs
)

check_snapshots() {
    local file
    diff -u <(printf '%s\n' "${annotated_sources[@]}" | sort) \
        <(cd "$positive/original" && find . -type f -print | sed 's|^\./||' | sort)
    diff -u <(printf '%s\n' "${annotated_sources[@]}" raw_vec/do_reserve_and_handle.rs \
        collections/vec_deque/join_head_and_tail_wrapping.rs | sort) \
        <(cd "$positive/verified" && find . -type f -print | sed 's|^\./||' | sort)
    diff -u <(printf '%s\n' collections/vec_deque/drain.rs collections/vec_deque/mod.rs raw_vec/mod.rs) \
        <(cd "$positive/with-directives" && find . -type f -print | sed 's|^\./||' | sort)
    diff -u <(printf '%s\n' "${annotated_sources[@]:1}" "${passthrough_sources[@]}" | sort) \
        <(cd "$alloc_src" && find collections/vec_deque -type f -print | sort)
    for file in "${annotated_sources[@]}"; do
        diff -u "$alloc_src/$file" "$positive/original/$file"
    done
}

annotate_stock_method() {
    local file=$1 signature=$2
    cat > stock-spec.tmp
    awk -v signature="$signature" -v specs="stock-spec.tmp" '
        $0 == signature " {" {
            count++; print signature
            while ((getline line < specs) > 0) print line
            match(signature, /^[[:space:]]*/); print substr(signature, 1, RLENGTH) "{"
            next
        }
        {print}
        END {if (count != 1) exit 1}
    ' "$file" > annotated-stock
    rm -f stock-spec.tmp
    mv annotated-stock "$file"
}

stage_vec_deque() {
    local stock=$stock_vf/tests/rust/safe_abstraction/vec/original file stub
    if [[ ! -x $stock_vf/bin/verifast ]]; then
        (set +u; unset VERIFAST_HOME; source "$positive/../../../../setup-verifast-home")
    fi
    if ! rustup toolchain list | grep -Fq "$nightly-"; then
        rustup toolchain install "$nightly"
    fi
    [[ $(head -1 "$stock_vf/bin/VERSION") == "$VFVERSION" ]]
    tmp=$(mktemp -d)
    trap 'rm -rf -- "$tmp"' EXIT
    cd "$tmp"
    check_snapshots
    cp -R "$stock" scaffold
    while IFS= read -r -d '' file; do
        if grep -q CURRENT_RUSTC_VERSION "$file"; then
            sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$file" > substituted
            cat substituted > "$file"
        fi
    done < <(find scaffold -type f -name '*.rs' -print0)
    # Install the same formatted-debug-assert expansion in the stock
    # scaffold before overlaying any source snapshots. Its disabled branch
    # disappears before the early MIR consumed by the two stock tools.
    [[ $(sed -n '233p' scaffold/lib.rs) == '#![feature(intra_doc_pointers)]' ]]
    {
        head -n 233 scaffold/lib.rs
        cat <<'RUST'

macro_rules! debug_assert {
    ($cond:expr $(,)?) => { ::core::debug_assert!($cond) };
    ($cond:expr, $($message:tt)+) => {
        #[cfg(debug_assertions)]
        ::core::debug_assert!($cond, $($message)+)
    };
}

RUST
        tail -n +234 scaffold/lib.rs
    } > scaffold-lib.rs
    mv scaffold-lib.rs scaffold/lib.rs
    mv scaffold original
    for file in "${passthrough_sources[@]}"; do
        mkdir -p "original/${file%/*}"
        cp "$alloc_src/$file" "original/$file"
    done
    cp -R "$positive/original/." original/
    for file in "${annotated_sources[@]}" "${passthrough_sources[@]}"; do
        cmp "$alloc_src/$file" "original/$file"
    done
    cp -R original with-directives
    cp -R "$positive/with-directives/." with-directives/
    cp -R with-directives verified
    cp -R "$positive/verified/." verified/
    annotate_stock_method verified/collections/mod.rs '    pub const fn kind(&self) -> TryReserveErrorKind' <<'SPEC'
    /*@
    req thread_token(currentThread) &*& exists(?snapshot) &*& if snapshot {
        [?f](*self |-> ?e) &*& <TryReserveError>.own(currentThread, e) &*&
        ens [f](*self |-> e) &*& <TryReserveError>.own(currentThread, e) &*& thread_token(currentThread) &*& <TryReserveErrorKind>.own(currentThread, result)
    } else {
        [?q]lifetime_token(?k) &*& [_]TryReserveError_share(k, currentThread, self) &*& ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& <TryReserveErrorKind>.own(currentThread, result)
    };
    @*/
    //@ ens true;
    /*@ safety_proof { close exists(false); call(); } @*/
    //@ assume_correct
SPEC
    annotate_stock_method verified/alloc.rs 'pub const fn handle_alloc_error(layout: Layout) -> !' <<'SPEC'
//@ req <std::alloc::Layout>.own(currentThread, layout);
//@ ens false;
//@ assume_correct
SPEC
    # The staged allocator is the crate's unit struct, with no owned fields.
    cat >> verified/alloc.rs <<'SPEC'

//@ pred <Global>.own(t, g) = true;
SPEC
    stub=$(rustc +"$nightly" --crate-type proc-macro --crate-name safety --print file-names "$positive/safety_stub.rs")
    rustc +"$nightly" --crate-type proc-macro --crate-name safety "$positive/safety_stub.rs" --out-dir .
    rust_args=(--edition=2024 --crate-name=alloc "--extern=safety=$stub" -Cpanic=abort -Cdebug-assertions=no -Coverflow-checks=no -Awarnings
               '-Zcrate-attr=feature(register_tool)' '-Zcrate-attr=register_tool(lint)')
}

prepare_vf() {
    local bin=$tmp/verifast/bin entry
    # Resolve the opaque iterator types in the same header as their ownership
    # laws. The stock executable and its installed files are kept intact.
    mkdir -p "$bin/rust/std" || return 1
    for entry in "$stock_vf"/bin/*; do
        case ${entry##*/} in
            rust) ;;
            verifast) cp "$entry" "$bin/verifast" || return 1 ;;
            *) ln -s "$entry" "$bin/" || return 1 ;;
        esac
    done
    for entry in "$stock_vf"/bin/rust/*; do
        [[ ${entry##*/} == std ]] || ln -s "$entry" "$bin/rust/" || return 1
    done
    cmp "$stock_vf/bin/verifast" "$bin/verifast" || return 1
    cat "$stock_vf/bin/rust/std/lib.rsspec" "$positive/primitives.rsspec" > "$bin/rust/std/lib.rsspec" || return 1
}

run_vf() {
    local tree=$1 bin=$tmp/verifast/bin
    shift
    [[ -x $bin/verifast && -s $bin/rust/std/lib.rsspec ]] || prepare_vf || return 1
    # The Rust frontend appends its ghost command definitions to the included block.
    "$bin/verifast" -skip_specless_fns -ignore_unwind_paths -allow_dead_code -allow_assume \
        -verbose 1 \
        -rustc_args "${rust_args[*]} -Aincomplete_include" "$@" "$tree/lib.rs"
}

run_refinement() {
    "$stock_vf/bin/refinement-checker" --verbose 1 \
        --rustc-args "${rust_args[*]}" "$@"
}

stage_client() {
    local tree=$1
    {
        printf '\n'
        cat "$positive/client.rs"
    } >> "$tree/collections/vec_deque/drain.rs"
}

run_native_smoke() (
    set -euo pipefail
    local sysroot rust_sources host file variant
    sysroot=$(rustc +"$nightly" --print sysroot) || exit 1
    rust_sources=$sysroot/lib/rustlib/src/rust/library
    if [[ ! -d $rust_sources ]]; then
        rustup component add rust-src --toolchain "$nightly" || exit 1
    fi
    host=$(rustc +"$nightly" -vV | sed -n 's/^host: //p') || exit 1
    mkdir native-library || exit 1
    # Cargo reads the pinned vendor tree in place. The native source copy only
    # needs the Rust build inputs, so omit the toolchain's Python utilities.
    tar -C "$rust_sources" --exclude='./vendor' --exclude='*.py' -cf - . |
        tar -C native-library -xf - || exit 1
    ln -s "$rust_sources/vendor" native-library/vendor || exit 1
    mkdir -p native/src native-library/alloc/safety .cargo || exit 1
    for file in "${annotated_sources[@]}" "${passthrough_sources[@]}"; do
        cp "original/$file" "native-library/alloc/src/$file" || exit 1
        cmp "$alloc_src/$file" "native-library/alloc/src/$file" || exit 1
    done
    # The exhausted-iterator regression must also exercise the checkout's caller.
    file=vec/into_iter.rs
    cp "$alloc_src/$file" "native-library/alloc/src/$file" || exit 1
    cmp "$alloc_src/$file" "native-library/alloc/src/$file" || exit 1
    cp "$positive/smoke.rs" native/src/main.rs || exit 1
    cp "$positive/safety_stub.rs" native-library/alloc/safety/lib.rs || exit 1
    # Rebuild std against the staged alloc so std and the test use the same lang items.
    awk '
        /^\[dependencies\]$/ {
            print
            print "safety = { path = \"safety\" }"
            sections++
            next
        }
        { print }
        END { if (sections != 1) exit 1 }
    ' native-library/alloc/Cargo.toml > alloc-manifest || exit 1
    mv alloc-manifest native-library/alloc/Cargo.toml || exit 1
    cat > native-library/alloc/safety/Cargo.toml <<'TOML' || exit 1
[package]
name = "safety"
version = "0.0.0"
edition = "2024"
[lib]
path = "lib.rs"
proc-macro = true
TOML
    cat > .cargo/config.toml <<'TOML' || exit 1
[source.crates-io]
replace-with = "vendored-sources"
[source.vendored-sources]
directory = "native-library/vendor"
TOML
    cat > native/Cargo.toml <<'TOML' || exit 1
[package]
name = "deque-smoke"
version = "0.0.0"
edition = "2024"
[profile.dev]
debug = 0
debug-assertions = true
[lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ['cfg(vec_deque_unwind)'] }
TOML
    export __CARGO_TESTS_ONLY_SRC_ROOT="$PWD/native-library"
    export CARGO_TARGET_DIR="$PWD/native/target"
    export RUSTFLAGS='-Zcrate-attr=feature(register_tool) -Zcrate-attr=register_tool(lint)'
    for variant in abort unwind; do
        local extra=()
        if [[ $variant == unwind ]]; then extra=(--cfg vec_deque_unwind); fi
        CARGO_PROFILE_DEV_PANIC=$variant cargo +"$nightly" -Zbuild-std=std,panic_unwind,panic_abort rustc --offline \
            --manifest-path native/Cargo.toml --target "$host" -- "${extra[@]}" || exit 1
        native/target/"$host"/debug/deque-smoke || exit 1
        printf 'PASS  smoke.rs (panic=%s)\n' "$variant"
    done
)

diagnostic() {
    grep -m1 -E '(: error:|^error|^ERROR:|^Fatal error|: dead code)' "$1" || tail -1 "$1"
}

require_log() {
    local log=$1 entry=$2
    if ! grep -Fq -- "$entry" "$log"; then
        printf 'Missing in %s: %s\n' "$log" "$entry" >&2
        return 1
    fi
}

# Native refinement can accept byte-identical, unannotated functions. Require
# evidence of a body comparison and a successful VeriFast symbolic execution.
require_rust_body() {
    local vf_log=$1 native_log=$2 body=$3 native_name missing=0
    native_name=${body//"'a"/"'_"}
    native_name=${native_name//"'r"/"'_"}
    case $native_name in
        'vec::<'*|'raw_vec::<'*) native_name=${native_name#*::} ;;
        'collections::vec_deque::drain::<'*) native_name=${native_name#collections::vec_deque::drain::} ;;
        'collections::vec_deque::index::<'*) native_name=${native_name#collections::vec_deque::index::} ;;
        'collections::vec_deque::<'*) native_name=${native_name#collections::vec_deque::} ;;
    esac
    require_log "$vf_log" "Verifying function '$body'" || missing=1
    if ! grep -Fxq "Checking function body $native_name" "$native_log"; then
        printf 'Missing native check: %s\n' "$native_name" >&2
        missing=1
    fi
    (( missing == 0 )) || return 1
    if grep -Fxq 'No refinement errors found' "$native_log" &&
        grep -Eq '^0 errors found([[:space:]]|$)' "$vf_log"; then
        printf 'PASS  body %s\n' "$body"
    fi
}

collect_assumptions() {
    local tree=$1
    find "$tree" -type f -exec awk -v root="$tree/" '
        function flush_pending() {
            if (in_stmt) {
                print FILENAME ":" FNR ": unterminated assume statement" > "/dev/stderr"
                bad=1
                in_stmt=0
                stmt=""
            }
        }
        FNR == 1 { flush_pending(); name="" }
        in_stmt {
            part=$0
            sub(/^[[:space:]]*(\/\/@[[:space:]]*)?/, "", part)
            sub(/[[:space:]]+$/, "", part)
            if (part != "") stmt = stmt " " part
            if (index(part, ";") > 0) {
                print substr(FILENAME, length(root)+1) "|" name "|" stmt
                in_stmt=0
                stmt=""
            }
            next
        }
        /^[[:space:]]*\/\// && !/^[[:space:]]*\/\/@/ { next }
        match($0, /(^|[[:space:]])(lem|fn)[[:space:]]+[[:alnum:]_]+/) {
            name=$0
            sub(/^.*(lem|fn)[[:space:]]+/, "", name)
            sub(/[<(].*$/, "", name)
            sub(/^.*::/, "", name)
        }
        /(^|[^[:alnum:]_])assume([^[:alnum:]_]|$)/ {
            stmt=$0
            sub(/^[[:space:]]*(\/\/@[[:space:]]*)?/, "", stmt)
            sub(/[[:space:]]+$/, "", stmt)
            if (index(stmt, ";") > 0) {
                print substr(FILENAME, length(root)+1) "|" name "|" stmt
                stmt=""
            } else {
                in_stmt=1
            }
        }
        END {
            flush_pending()
            if (bad) exit 1
        }
    ' {} + | sort
}

audit_assumptions() {
    local tree=$1 input
    for input in original with-directives; do
        collect_assumptions "$input" > assumptions.input || return 1
        diff -u - assumptions.input <<'INTRINSIC' || return 1
vec/mod.rs|len|unsafe { intrinsics::assume(len <= T::MAX_SLICE_LEN) };
INTRINSIC
    done
    collect_assumptions "$tree" > assumptions.actual || return 1
    diff -u - assumptions.actual <<'EQUALITIES' || return 1
collections/vec_deque/drain.rs|drain_upcast_header|assume(is_subtype_of::<collections::vec_deque::VecDeque<T0, A0>, collections::vec_deque::VecDeque<T1, A1>>() && upcast::<collections::vec_deque::VecDeque<T0, A0>, collections::vec_deque::VecDeque<T1, A1>>(source) == collections::vec_deque::VecDeque::<T1, A1> { head: upcast(source.head), len: upcast(source.len), buf: upcast(source.buf) });
collections/vec_deque/iter.rs|Iter_send|assume(is_Sync(typeid(T)));
collections/vec_deque/iter_mut.rs|IterMut_send|assume(is_Send(typeid(T)));
collections/vec_deque/mod.rs|Dropper_send|assume(is_Send(typeid(T)));
collections/vec_deque/mod.rs|deque_borrow_outlives_allocator|assume(lifetime_inclusion(k, lft_of_type::<A>()));
collections/vec_deque/mod.rs|ring_mask_covariant|assume(ring_segments(init_mask::<T1>(bytes, cap), cap, head, len) == map(some, upcast_values::<T0, T1>(values)));
collections/vec_deque/mod.rs|usize_upcast_identity|assume(upcast::<usize, usize>(n) == n);
collections/vec_deque/mod.rs|wrapped_index_upcast_identity|assume(upcast::<WrappedIndex, WrappedIndex>(i) == i);
raw_vec/mod.rs|cap_upcast_preserves_value|assume(UsizeNoHighBit::as_inner(upcast(c)) == c.as_inner());
raw_vec/mod.rs|finish_grow|assume(take(allocLayout.size(), bytes) == before);
raw_vec/mod.rs|subtype_layout|assume(std::alloc::Layout::new::<T0>() == std::alloc::Layout::new::<T1>());
vec/mod.rs|len|unsafe { intrinsics::assume(len <= T::MAX_SLICE_LEN) };
EQUALITIES
    if grep -Eq '(^|[^[:alnum:]_])false([^[:alnum:]_]|$)' assumptions.actual; then
        printf 'forbidden false term inside collected assumption\n' >&2
        return 1
    fi
    # Bind the byte equality to the successful return pointer of this call.
    awk '
        /let r = self\.alloc\.grow\/\*@::<A, .a>@\*\/\(ptr, old_layout, new_layout\);/ { state=1; next }
        state==1 && /^[[:space:]]*\/\*@$/ { next }
        state==1 && /^[[:space:]]*match r \{$/ { state=2; next }
        state==2 && /^[[:space:]]*Result::Ok\(p\) => \{$/ { state=3; next }
        state==3 && /assert array_at_lft_\(alloc_id.lft, p.as_ptr\(\) as \*u8, \?new_size, \?bytes\);/ { state=4; next }
        state==4 && /assume\(take\(allocLayout.size\(\), bytes\) == before\);/ { matched++; state=0; next }
        state { exit 1 }
        END { if (matched != 1) exit 1 }
    ' "$tree/raw_vec/mod.rs" || return 1
    # Preserve partial matches across blank lines and ghost comment prefixes.
    find "$positive" original with-directives "$tree" -type f -exec awk '
        FNR == 1 { carry="" }
        {
            line=$0
            sub(/^[[:space:]]*(\/\/@[[:space:]]*)?/, "", line)
            line=carry " " line
            if (line ~ /assume[[:space:]]*\([[:space:]]*false/) {
                print FILENAME ":" FNR ": forbidden false assumption" > "/dev/stderr"
                bad=1
            }
            if (line ~ /assume[[:space:]]*\([[:space:]]*$/) carry="assume("
            else if (line ~ /assume[[:space:]]*$/) carry="assume"
            else carry=""
        }
        END { if (bad) exit 1 }
    ' {} + || return 1
    [[ -z $(find "$positive" original with-directives "$tree" -name '*.py' -print -quit) ]] || return 1
    printf 'PASS  assumptions (11 ghost, 1 stock Rust intrinsic, 0 false assumptions, 0 .py files)\n'
}

audit_wrappers() {
    local tree=$1
    if grep -rEn 'assume_correct|__VeriFast_wrapper' original with-directives; then
        return 1
    fi
    find "$tree" -type f -exec awk -v root="$tree/" '
        FNR == 1 { name="" }
        /__VeriFast_wrapper/ {
            remaining=$0
            while (match(remaining, /[[:alnum:]_]+__VeriFast_wrapper/)) {
                wrapper=substr(remaining, RSTART, RLENGTH)
                remaining=substr(remaining, RSTART+RLENGTH)
                file=substr(FILENAME, length(root)+1)
                allowed=(file == "collections/vec_deque/mod.rs" &&
                    wrapper ~ /^(allocator_ref|clone_allocator|copy_raw|copy_nonoverlapping_raw|deque_allocator|dropper_drop_body|expect_capacity|forget_guard|index_add|index_eq|index_le|index_lt|index_lt_ref|range_contains|slice_iter|slice_iter_mut|slice_range|slice_rotate_left|slice_rotate_right|split_copy|split_slice|usize_partial_cmp|wrapped_index_sum|apply_filter|drop_with_back_guard|expect_element|slice_suffix)__VeriFast_wrapper$/) ||
                    (file == "collections/vec_deque/drain.rs" &&
                    wrapper ~ /^(deque_nonnull_from_mut|drain_drop_slice|drain_publish_tail|drain_publish_zst|drain_range_clone)__VeriFast_wrapper$/)
                if (!allowed) {
                    print FILENAME ":" FNR ": unexpected wrapper " wrapper > "/dev/stderr"
                    bad=1
                }
            }
        }
        match($0, /(^|[[:space:]])fn[[:space:]]+[[:alnum:]_]+/) {
            name=substr($0, RSTART, RLENGTH)
            sub(/^.*fn[[:space:]]+/, "", name)
        }
        /assume_correct/ {
            line=$0; sub(/^[[:space:]]+/, "", line)
            if (line != "//@ assume_correct") bad=1
            print substr(FILENAME, length(root)+1) "|" name
        }
        END { if (bad) exit 1 }
    ' {} + | sort > wrappers.actual || return 1
    diff -u - wrappers.actual <<'WRAPPERS' || return 1
alloc.rs|handle_alloc_error
collections/mod.rs|kind
collections/vec_deque/drain.rs|deque_nonnull_from_mut__VeriFast_wrapper
collections/vec_deque/drain.rs|drain_range_clone__VeriFast_wrapper
collections/vec_deque/mod.rs|apply_filter__VeriFast_wrapper
collections/vec_deque/mod.rs|clone_allocator__VeriFast_wrapper
collections/vec_deque/mod.rs|copy_nonoverlapping_raw__VeriFast_wrapper
collections/vec_deque/mod.rs|copy_raw__VeriFast_wrapper
collections/vec_deque/mod.rs|deque_allocator__VeriFast_wrapper
collections/vec_deque/mod.rs|expect_capacity__VeriFast_wrapper
collections/vec_deque/mod.rs|expect_element__VeriFast_wrapper
collections/vec_deque/mod.rs|forget_guard__VeriFast_wrapper
collections/vec_deque/mod.rs|index_add__VeriFast_wrapper
collections/vec_deque/mod.rs|index_eq__VeriFast_wrapper
collections/vec_deque/mod.rs|index_le__VeriFast_wrapper
collections/vec_deque/mod.rs|index_lt__VeriFast_wrapper
collections/vec_deque/mod.rs|index_lt_ref__VeriFast_wrapper
collections/vec_deque/mod.rs|range_contains__VeriFast_wrapper
collections/vec_deque/mod.rs|slice_iter__VeriFast_wrapper
collections/vec_deque/mod.rs|slice_iter_mut__VeriFast_wrapper
collections/vec_deque/mod.rs|slice_range__VeriFast_wrapper
collections/vec_deque/mod.rs|slice_rotate_left__VeriFast_wrapper
collections/vec_deque/mod.rs|slice_rotate_right__VeriFast_wrapper
collections/vec_deque/mod.rs|slice_suffix__VeriFast_wrapper
collections/vec_deque/mod.rs|split_slice__VeriFast_wrapper
collections/vec_deque/mod.rs|usize_partial_cmp__VeriFast_wrapper
WRAPPERS
    awk '
        !wrapper && /^[[:space:]]*(pub\(super\) )?(unsafe )?fn [[:alnum:]_]+__VeriFast_wrapper[<(]/ {
            wrapper=1; match($0, /^[[:space:]]*/); indent=substr($0, 1, RLENGTH)
        }
        wrapper {
            print
            if ($0 == indent "}") wrapper=0
        }
    ' "$tree/collections/vec_deque/mod.rs" "$tree/collections/vec_deque/drain.rs" > deque-wrappers.actual || return 1
    sed -n -E '/^    pub fn allocator</,/^    }$/p' "$tree/collections/vec_deque/mod.rs" >> deque-wrappers.actual || return 1
    sha256sum --status --check <<CHECKSUMS || return 1
eaca6f747ed17d93c25888a1c7f51c933c21df08a2c93a8ba844eab538ff5c75  deque-wrappers.actual
6e6f9661f2f12d2ec114d0ffe8919ca38983fafca2a3497d5f7d1e1e9ee1bdbd  $positive/primitives.rsspec
CHECKSUMS
    sed -n -E '/^    pub const fn kind\(&self\) -> TryReserveErrorKind/,/^    }$/p' "$tree/collections/mod.rs" > support-contracts.actual || return 1
    sed -n -E '/^pub const fn handle_alloc_error\(/,/^}$/p' "$tree/alloc.rs" >> support-contracts.actual || return 1
    diff -u - support-contracts.actual <<'SUPPORT' || return 1
    pub const fn kind(&self) -> TryReserveErrorKind
    /*@
    req thread_token(currentThread) &*& exists(?snapshot) &*& if snapshot {
        [?f](*self |-> ?e) &*& <TryReserveError>.own(currentThread, e) &*&
        ens [f](*self |-> e) &*& <TryReserveError>.own(currentThread, e) &*& thread_token(currentThread) &*& <TryReserveErrorKind>.own(currentThread, result)
    } else {
        [?q]lifetime_token(?k) &*& [_]TryReserveError_share(k, currentThread, self) &*& ens [q]lifetime_token(k) &*& thread_token(currentThread) &*& <TryReserveErrorKind>.own(currentThread, result)
    };
    @*/
    //@ ens true;
    /*@ safety_proof { close exists(false); call(); } @*/
    //@ assume_correct
    {
        self.kind.clone()
    }
pub const fn handle_alloc_error(layout: Layout) -> !
//@ req <std::alloc::Layout>.own(currentThread, layout);
//@ ens false;
//@ assume_correct
{
    const fn ct_error(_: Layout) -> ! {
        panic!("allocation failed");
    }

    #[inline]
    fn rt_error(layout: Layout) -> ! {
        // SAFETY: Safe to call; we control this function.
        unsafe {
            __rust_alloc_error_handler(layout.size(), layout.align());
        }
    }

    #[cfg(not(panic = "immediate-abort"))]
    {
        core::intrinsics::const_eval_select((layout,), ct_error, rt_error)
    }

    #[cfg(panic = "immediate-abort")]
    ct_error(layout)
}
SUPPORT
    printf 'PASS  wrappers (24 primitive adapters, pinned verified adapters and shell bodies, 2 stock support assume_correct, 0 target assume_correct)\n'
}

require_raw_vec_targets() {
    local vf_log=$1 native_log=$2 method missing=0
    require_rust_body "$vf_log" "$native_log" 'raw_vec::RawVec::<T>::new' || missing=1
    for method in new_in with_capacity_in try_with_capacity_in from_raw_parts_in from_nonnull_in \
                  ptr capacity allocator grow_one shrink_to_fit reserve try_reserve reserve_exact try_reserve_exact; do
        require_rust_body "$vf_log" "$native_log" "raw_vec::RawVec::<T, A>::$method" || missing=1
    done
    for method in new_in with_capacity_in try_with_capacity_in try_allocate_in from_raw_parts_in from_nonnull_in \
                  ptr non_null capacity allocator grow_one shrink_to_fit shrink shrink_unchecked deallocate \
                  reserve try_reserve reserve_exact try_reserve_exact needs_to_grow grow_exact grow_amortized \
                  current_memory finish_grow set_ptr_and_cap reserve::do_reserve_and_handle; do
        require_rust_body "$vf_log" "$native_log" "raw_vec::RawVecInner::<A>::$method" || missing=1
    done
    for method in new_cap layout_array handle_error; do
        require_rust_body "$vf_log" "$native_log" "raw_vec::$method" || missing=1
    done
    require_rust_body "$vf_log" "$native_log" 'raw_vec::<raw_vec::RawVec<T, A> as core::ops::Drop>::drop' || missing=1
    (( missing == 0 ))
}

require_vec_deque_targets() {
    local vf_log=$1 native_log=$2 method adapter missing=0
    local deque='collections::vec_deque'
    # The 40 verified Challenge 25 targets.
    for method in push_unchecked buffer_read buffer_write buffer_range \
                  copy copy_nonoverlapping wrap_copy copy_slice \
                  handle_capacity_increase from_contiguous_raw_parts_in abort_shrink \
                  get get_mut swap pop_front pop_back grow as_slices as_mut_slices \
                  push_front push_back reserve_exact reserve try_reserve_exact try_reserve \
                  shrink_to insert remove rotate_left_inner rotate_right_inner rotate_left \
                  rotate_right make_contiguous range range_mut split_off append truncate retain_mut drain; do
        require_rust_body "$vf_log" "$native_log" "$deque::VecDeque::<T, A>::$method" || missing=1
    done
    for method in wrap_add wrap_sub to_wrapped_index ptr capacity len is_empty is_full \
                  is_contiguous push_front_unchecked slice_ranges push_front_mut push_back_mut insert_mut \
                  new_in with_capacity_in; do
        require_rust_body "$vf_log" "$native_log" "$deque::VecDeque::<T, A>::$method" || missing=1
    done
    require_rust_body "$vf_log" "$native_log" \
        "$deque::drain::<<$deque::drain::Drain<'_, T, A> as core::ops::Drop>::drop::DropGuard<'r, 'a, T, A> as core::ops::Drop>::drop::join_head_and_tail_wrapping" || missing=1
    local drain="$deque::drain"
    for method in new as_slices; do
        require_rust_body "$vf_log" "$native_log" "$drain::Drain::<'a, T, A>::$method" || missing=1
    done
    for method in next size_hint; do
        require_rust_body "$vf_log" "$native_log" "$drain::<$drain::Drain<'_, T, A> as core::iter::Iterator>::$method" || missing=1
    done
    require_rust_body "$vf_log" "$native_log" "$drain::<$drain::Drain<'_, T, A> as core::iter::DoubleEndedIterator>::next_back" || missing=1
    require_rust_body "$vf_log" "$native_log" "$deque::<$deque::VecDeque<T, A> as core::ops::IndexMut<usize>>::index_mut" || missing=1
    for adapter in deque_nonnull_from_mut drain_range_clone; do
        require_log "$native_log" "Entering inlined call of $drain::${adapter}__VeriFast_wrapper" || missing=1
    done
    local drain_drop="<$drain::Drain<'_, T, A> as core::ops::Drop>::drop"
    require_log "$native_log" "Checking function body $drain_drop" || missing=1
    require_log "$native_log" "Checking function body <$drain_drop::DropGuard<'_, '_, T, A> as core::ops::Drop>::drop" || missing=1
    for adapter in drain_drop_slice drain_publish_tail drain_publish_zst; do
        if require_log "$vf_log" "Verifying function '$drain::${adapter}__VeriFast_wrapper'" &&
            require_log "$native_log" "Entering inlined call of $drain::${adapter}__VeriFast_wrapper"; then
            if grep -Fxq 'No refinement errors found' "$native_log" &&
                grep -Eq '^0 errors found([[:space:]]|$)' "$vf_log"; then
                printf 'PASS  body %s verified and inlined\n' "$drain::${adapter}__VeriFast_wrapper"
            fi
        else
            missing=1
        fi
    done
    require_log "$vf_log" "Verifying function '$deque::drop_with_back_guard__VeriFast_wrapper'" || missing=1
    for adapter in apply_filter drop_with_back_guard expect_element slice_suffix; do
        require_log "$native_log" "Entering inlined call of $deque::${adapter}__VeriFast_wrapper" || missing=1
    done
    require_rust_body "$vf_log" "$native_log" "$deque::iter::Iter::<'a, T>::new" || missing=1
    require_rust_body "$vf_log" "$native_log" "$deque::iter_mut::IterMut::<'a, T>::new" || missing=1
    for method in from_arbitrary_number add sub zero abs_diff as_index is_zero; do
        require_rust_body "$vf_log" "$native_log" "$deque::index::WrappedIndex::$method" || missing=1
    done
    require_rust_body "$vf_log" "$native_log" "$deque::index::wrap_index" || missing=1
    require_rust_body "$vf_log" "$native_log" "$deque::index::<$deque::index::WrappedIndex as core::ops::Add<usize>>::add" || missing=1
    require_rust_body "$vf_log" "$native_log" "$deque::index::<$deque::index::WrappedIndex as core::cmp::PartialEq<usize>>::eq" || missing=1
    require_rust_body "$vf_log" "$native_log" "$deque::index::<$deque::index::WrappedIndex as core::cmp::PartialOrd<usize>>::partial_cmp" || missing=1
    require_log "$vf_log" "Verifying function '$deque::dropper_drop_body__VeriFast_wrapper'" || missing=1
    if awk -v deque="$deque" '
        inside && /^Checking function body / { exit }
        $0 == "Checking function body <" deque "::Dropper<\047_, T> as core::ops::Drop>::drop" { inside=1 }
        inside && index($0, "Entering inlined call of " deque "::dropper_drop_body__VeriFast_wrapper with genv=") {
            inlined=1
            exit
        }
        END { exit !inlined }
    ' "$native_log"; then
        if grep -Fxq 'No refinement errors found' "$native_log" &&
            grep -Eq '^0 errors found([[:space:]]|$)' "$vf_log"; then
            printf 'PASS  Dropper destructor body verified and inlined\n'
        fi
    else
        printf 'Missing native inlining of Dropper destructor body\n' >&2
        missing=1
    fi
    for method in reserve_exact reserve append; do
        if ! awk -v body="$deque::VecDeque::<T, A>::$method" -v adapter="$deque::expect_capacity__VeriFast_wrapper" '
            inside && /^Checking function body / { exit }
            $0 == "Checking function body " body { inside=1 }
            inside && index($0, "Entering inlined call of " adapter " with genv=") { inlined=1; exit }
            END { exit !inlined }
        ' "$native_log"; then
            printf 'Missing native inlining of capacity expect in %s\n' "$method" >&2
            missing=1
        fi
    done
    require_log "$native_log" "Entering inlined call of $deque::slice_range__VeriFast_wrapper" || missing=1
    require_log "$native_log" "Entering inlined call of $deque::index::wrapped_index_sum__VeriFast_wrapper" || missing=1
    require_log "$vf_log" "Verifying function '$deque::index::wrapped_index_sum__VeriFast_wrapper'" || missing=1
    for method in range_contains forget_guard index::index_lt_ref; do
        require_log "$native_log" "Entering inlined call of $deque::${method}__VeriFast_wrapper" || missing=1
    done
    for adapter in allocator_ref clone_allocator deque_allocator slice_iter slice_iter_mut slice_rotate_left slice_rotate_right split_copy; do
        case $adapter in
            allocator_ref) method=allocator ;;
            clone_allocator|deque_allocator|split_copy) method=split_off ;;
            slice_iter) method=range ;;
            slice_iter_mut) method=range_mut ;;
            *) method=make_contiguous ;;
        esac
        if ! awk -v body="$deque::VecDeque::<T, A>::$method" -v adapter="$deque::${adapter}__VeriFast_wrapper" '
            inside && /^Checking function body / { exit }
            $0 == "Checking function body " body { inside=1 }
            inside && index($0, "Entering inlined call of " adapter " with genv=") { inlined=1; exit }
            END { exit !inlined }
        ' "$native_log"; then
            printf 'Missing native inlining of %s in %s\n' "$adapter" "$method" >&2
            missing=1
        fi
    done
    require_log "$vf_log" "Verifying function '$deque::allocator_ref__VeriFast_wrapper'" || missing=1
    require_log "$vf_log" "Verifying function '$deque::split_copy__VeriFast_wrapper'" || missing=1
    (( missing == 0 ))
}
