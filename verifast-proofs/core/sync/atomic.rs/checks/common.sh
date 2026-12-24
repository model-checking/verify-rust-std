# Shared pure-Bash helpers for Challenge 7 VeriFast positive and negative suites.
# Sourced by verify.sh and ../atomic.rs-negative/verify.sh.
shopt -u patsub_replacement 2>/dev/null || true

TC="+nightly-2026-11-21"
HOST="x86_64-unknown-linux-gnu"
ARM="aarch64-unknown-linux-gnu"
ATOMIC="sync::atomic::"
FAMILIES=(access rmw pointer-access pointer-rmw u32 readonly)
ACCESS_METHODS=(load store compare_exchange compare_exchange_weak)
RMW_METHODS=(swap fetch_add fetch_sub fetch_and fetch_nand fetch_or fetch_xor fetch_max fetch_min)
PTR_RMW_METHODS=(fetch_byte_add fetch_byte_sub fetch_and fetch_or fetch_xor)
BOOL_RMW_METHODS=(swap fetch_and fetch_or fetch_xor fetch_nand fetch_not)
BACKTRACE_TAR_SHA="c35fcaad87894021e190dba3da7ce47ec5fbad7d59f0d3df457bb36f4f8a0901"
BACKTRACE_GITLINK="160000 d902726a1dcdc1e1c66f73d1162181b5423c645b"

unpack_bundle() {
    local bundle=$1 outdir=$2
    mkdir -p "$outdir"
    awk -v dir="$outdir" '
        /^\/\/ === file: .+ ===$/ {
            if (out != "") close(out)
            name = substr($0, 14, length($0) - 17)
            out = dir "/" name
            next
        }
        out != "" { print > out }
    ' "$bundle"
}

init_env() {
    PROOF=$(cd "$1" && pwd)
    CHECKS_SRC="$PROOF/checks"
    TOOLS=$(cd "$2" && pwd)
    WORK=$(cd "$3" && pwd)
    CHECKS="$WORK/checks"
    TOOL_TESTS="$WORK/tool-tests"
    REPO=$(cd "$PROOF/../../../.." && pwd)
    LIB="$REPO/library"
    CORE="$LIB/core/src"
    BOOK="$REPO/doc/src/challenges/0007-atomic-types.md"
    LAST_LOG="$WORK/last.log"

    mkdir -p "$WORK/library" "$CHECKS/threads" "$TOOL_TESTS"
    ln -sfn "$LIB/stdarch" "$WORK/library/stdarch"
    ln -sfn "$LIB/portable-simd" "$WORK/library/portable-simd"

    unpack_bundle "$CHECKS_SRC/tool_tests.rs" "$TOOL_TESTS"
    local b
    for b in bool integer pointer u32 storage readonly; do
        unpack_bundle "$CHECKS_SRC/${b}.rs" "$CHECKS"
    done
    unpack_bundle "$CHECKS_SRC/threads.rs" "$CHECKS/threads"

    append_std_gh() {
        local gh=$1 dst=$2
        printf '\n' >> "$dst"
        sed 's/\bsync::atomic::/std::sync::atomic::/g' "$CHECKS/$gh" >> "$dst"
    }
    append_std_gh u32-storage.gh "$CHECKS/threads/u32.rs"
    append_std_gh bool-storage.gh "$CHECKS/threads/boolean.rs"
    append_std_gh integer-prepare.gh "$CHECKS/threads/width.rs"
    append_std_gh readonly-storage.gh "$CHECKS/threads/readonly.rs"

    SYSROOT=$(rustc "$TC" --print sysroot)
    TOKEN_LD="$SYSROOT/lib:$SYSROOT/lib/rustlib/$HOST/lib"
    SOURCE_TOKENS="$WORK/source-tokens"
    CHECK_MIR="$WORK/check-mir"
    VF_BASE=("$TOOLS/bin/verifast" -shared -verbose 1)

    run_expect "build Rust token comparison" 0 0 -- \
        rustc "$TC" --edition=2024 -Cprefer-dynamic -L "native=$SYSROOT/lib" \
        "$CHECKS_SRC/source_tokens.rs" -o "$SOURCE_TOKENS"

    run_expect "build MIR and inventory checker" 0 0 -- \
        rustc "$TC" --edition=2024 -O "$CHECKS_SRC/check_mir.rs" -o "$CHECK_MIR"
}

build_safety_macro() {
    run_expect "production safety proc macro" 0 0 -- \
        cargo "$TC" build --locked -j1 --manifest-path "$LIB/Cargo.toml" -p safety --target-dir "$WORK/deps"
    SAFETY="$WORK/deps/debug/libsafety.so"
}

run_expect() {
    local label=$1 expected=$2 nmarkers=$3
    shift 3
    local markers=()
    local i
    for ((i = 0; i < nmarkers; i++)); do
        markers+=("$1")
        shift
    done
    if [[ ${1:-} != -- ]]; then
        echo "Internal error: run_expect missing -- for $label" >&2
        exit 2
    fi
    shift

    set +e
    "$@" > "$LAST_LOG" 2>&1
    local rc=$?
    set -e

    local missing=()
    local m
    for m in "${markers[@]}"; do
        if ! grep -Fq -- "$m" "$LAST_LOG"; then
            missing+=("$m")
        fi
    done

    local bad_incons=0
    if grep -Fq "Detected an inconsistency" "$LAST_LOG"; then
        bad_incons=1
    fi

    if [[ $rc -ne $expected || ${#missing[@]} -gt 0 || $bad_incons -ne 0 ]]; then
        echo "FAIL $label: exit $rc, expected $expected, missing (${missing[*]}), inconsistency=$bad_incons" >&2
        awk '
            /error:|panicked at|Fatal error|^ERROR:/ { if (!first) first = NR }
            { lines[NR] = $0 }
            END {
                s = first ? (first > 2 ? first - 2 : 1) : (NR > 20 ? NR - 19 : 1)
                e = first ? (first + 20 < NR ? first + 20 : NR) : NR
                for (i = s; i <= e; i++) print lines[i]
                if (e < NR) {
                    print "--- tail ---"
                    for (i = (NR > 10 ? NR - 9 : 1); i <= NR; i++) print lines[i]
                }
            }
        ' "$LAST_LOG" >&2
        exit 1
    fi

    if [[ $expected -ne 0 ]]; then
        echo "PASS $label (expected rejection)"
    else
        echo "PASS $label"
    fi
}

replace_one() {
    local file=$1 old=$2 new=$3
    CH7_OLD="$old" CH7_NEW="$new" "$CHECK_MIR" replace "$file"
}

core_flags_str() {
    local target=$1
    printf '%s' "--target=$target --edition=2024 --crate-name=core -Awarnings -Cpanic=unwind -Cdebug-assertions=no --extern=safety=$SAFETY"
}

dump_original_mir() {
    local target=$1
    local mir="$WORK/${target}-mir"
    local owners="$WORK/owners-${target}.tsv"
    local filters="sync::atomic & built | wrapping_mul & runtime-post-cleanup | mem::size_of & runtime-post-cleanup"
    rm -rf "$mir"
    run_expect "$target production MIR" 0 0 -- \
        rustc "$TC" --target="$target" --edition=2024 --crate-name=core -Awarnings \
        -Cpanic=unwind -Cdebug-assertions=no "--extern=safety=$SAFETY" \
        --crate-type=lib "-Zdump-mir=$filters" -Zdump-mir-exclude-pass-number \
        "-Zdump-mir-dir=$mir" --emit=metadata -o "$WORK/libcore.rmeta" "$CORE/lib.rs"
    run_expect "$target atomic layout" 0 0 -- \
        rustc "$TC" --target="$target" --edition=2024 "--extern=core=$WORK/libcore.rmeta" \
        "-Ldependency=$(dirname "$SAFETY")" --crate-type=lib --emit=metadata \
        -o "$WORK/layout.rmeta" "$CHECKS/layout.rs"
    "$CHECK_MIR" mir "$mir" "$target" "$owners"
}

dump_witness_mir() {
    local wmir="$WORK/witness-mir-${CRATE_FAMILY}"
    rm -rf "$wmir"
    run_expect "$CRATE_TARGET $CRATE_FAMILY witness MIR" 0 0 -- \
        rustc "$TC" $(core_flags_str "$CRATE_TARGET") --crate-type=lib \
        "-Zdump-mir=ch7_ & built" -Zdump-mir-exclude-pass-number \
        "-Zdump-mir-dir=$wmir" --emit=metadata -o "$WORK/witness-${CRATE_FAMILY}.rmeta" "$CRATE_ROOT"
    CRATE_WITNESS_MIR="$wmir"
}

owner_of() {
    local target=$1 scalar=$2
    awk -F'\t' -v k="$scalar" '$1 == k { print $2; found = 1; exit } END { if (!found) exit 1 }' "$WORK/owners-${target}.tsv"
}

scalar_types_for() {
    local target=$1
    if [[ $target == "$ARM" ]]; then
        printf '%s\n' i8 u8 i16 u16 i32 u32 i64 u64 isize usize i128 u128
    else
        printf '%s\n' i8 u8 i16 u16 i32 u32 i64 u64 isize usize
    fi
}

setup_crate() {
    local target=$1 family=$2
    CRATE_TARGET=$target
    CRATE_FAMILY=$family
    CRATE_SRC="$WORK/library/core/src"
    CRATE_ATOMIC="$CRATE_SRC/sync/atomic.rs"
    CRATE_INTR="$CRATE_SRC/intrinsics/mod.rs"
    CRATE_ROOT="$CRATE_SRC/lib.rs"
    CRATE_REPORT="$WORK/scope.tsv"
    CRATE_ROOTFILE="$WORK/roots.txt"
    CRATE_PANIC=0
    if [[ $family == access || $family == pointer-access || $family == u32 || $family == readonly ]]; then
        CRATE_PANIC=1
    fi

    rm -rf "$CRATE_SRC"
    mkdir -p "$(dirname "$CRATE_SRC")"
    cp -a "$CORE" "$CRATE_SRC"

    GIT_CEILING_DIRECTORIES="$WORK" git -C "$CRATE_SRC" apply --whitespace=nowarn "$PROOF/specs/${family}.diff"
    if [[ $target == "$ARM" && ( $family == access || $family == rmw || $family == readonly ) ]]; then
        replace_one "$CRATE_ATOMIC" \
            "t == typeid(i8) || t == typeid(i16) || t == typeid(i32) || t == typeid(i64) || t == typeid(isize)" \
            "t == typeid(i8) || t == typeid(i16) || t == typeid(i32) || t == typeid(i64) || t == typeid(isize) || t == typeid(i128)"
        replace_one "$CRATE_ATOMIC" \
            "t == typeid(u8) || t == typeid(u16) || t == typeid(u32) || t == typeid(u64) || t == typeid(usize)" \
            "t == typeid(u8) || t == typeid(u16) || t == typeid(u32) || t == typeid(u64) || t == typeid(usize) || t == typeid(u128)"
    fi

    local rel
    for rel in lib.rs sync/atomic.rs intrinsics/mod.rs cell.rs ptr/mod.rs ptr/mut_ptr.rs; do
        LD_LIBRARY_PATH="$TOKEN_LD" "$SOURCE_TOKENS" "$CORE/$rel" "$CRATE_SRC/$rel" >/dev/null
    done

    CRATE_PROD_ROOTS=()
    CRATE_WANTED=()
    CRATE_CLIENT_ROOTS=()

    add_methods() {
        local scalar=$1; shift
        local owner m
        owner=$(owner_of "$target" "$scalar")
        for m in "$@"; do
            CRATE_PROD_ROOTS+=("${ATOMIC}${owner}::${m}")
            CRATE_WANTED+=("${ATOMIC}Atomic::<${scalar}>::${m}")
        done
    }

    local scalar
    if [[ $family == access || $family == rmw ]]; then
        local methods=()
        if [[ $family == access ]]; then methods=("${ACCESS_METHODS[@]}"); else methods=("${RMW_METHODS[@]}"); fi
        while IFS= read -r scalar; do
            add_methods "$scalar" from_ptr as_ptr "${methods[@]}"
        done < <(scalar_types_for "$target")
        if [[ $family == access ]]; then
            add_methods bool from_ptr as_ptr load store
        else
            add_methods bool from_ptr as_ptr "${BOOL_RMW_METHODS[@]}"
        fi
    elif [[ $family == u32 ]]; then
        CRATE_PROD_ROOTS+=("ptr::write" "ptr::mut_ptr::{impl#0}::write")
        CRATE_WANTED+=("ptr::write")
        add_methods u32 from_ptr as_ptr "${ACCESS_METHODS[@]}" swap fetch_add fetch_sub
    elif [[ $family == readonly ]]; then
        add_methods bool from_ptr as_ptr load
        while IFS= read -r scalar; do
            add_methods "$scalar" from_ptr as_ptr load
        done < <(scalar_types_for "$target")
        add_methods "*mut T" from_ptr as_ptr load
        CRATE_PROD_ROOTS+=("${ATOMIC}atomic_store" "${ATOMIC}atomic_compare_exchange" "${ATOMIC}atomic_compare_exchange_weak")
        CRATE_WANTED+=("${ATOMIC}atomic_store" "${ATOMIC}atomic_compare_exchange" "${ATOMIC}atomic_compare_exchange_weak")
    else
        add_methods u8 from_ptr as_ptr
        if [[ $family == pointer-access ]]; then
            add_methods "*mut T" from_ptr as_ptr swap "${ACCESS_METHODS[@]}"
        else
            add_methods "*mut T" from_ptr as_ptr swap "${PTR_RMW_METHODS[@]}"
        fi
    fi

    if [[ $CRATE_PANIC -eq 1 ]]; then
        CRATE_PROD_ROOTS+=("intrinsics::abort_immediate" "intrinsics::caller_location")
    fi
}

add_module() {
    local name=$1 parent=$2 files_csv=$3; shift 3
    printf '\nmod %s;\n' "$name" >> "$parent"
    local dir
    if [[ $parent == "$CRATE_ROOT" ]]; then
        dir="$CRATE_SRC"
    else
        dir="${parent%.rs}"
        mkdir -p "$dir"
    fi
    : > "$dir/${name}.rs"
    local f
    IFS=, read -ra file_list <<< "$files_csv"
    for f in "${file_list[@]}"; do
        cat "$CHECKS/$f" >> "$dir/${name}.rs"
        printf '\n' >> "$dir/${name}.rs"
    done
    local prefix="${name}::"
    if [[ $parent == "$CRATE_ATOMIC" ]]; then
        prefix="${ATOMIC}${name}::"
    fi
    local fn
    for fn in "$@"; do
        CRATE_CLIENT_ROOTS+=("${prefix}${fn}")
    done
}

attach_clients() {
    local target=$CRATE_TARGET family=$CRATE_FAMILY
    local types=() t
    while IFS= read -r t; do types+=("$t"); done < <(scalar_types_for "$target")

    if [[ $family == access ]]; then
        local width_fns=(disjoint_views)
        for t in "${types[@]}"; do
            case $t in i8|i16|i32|i64|u64|i128|u128) width_fns+=("${t}_view") ;; esac
        done
        local m w
        for m in view store load; do
            for w in 8 16; do width_fns+=("borrowed_${m}${w}"); done
        done
        add_module ch7_width "$CRATE_ROOT" "integer-prepare.gh,integer-storage.gh,width.rs" "${width_fns[@]}"

        local cas_fns=()
        for t in "${types[@]}"; do cas_fns+=("cas_${t}"); done
        add_module ch7_integer "$CRATE_ROOT" "integer-prepare.gh,integer-storage.gh,integer_cas_client.rs" "${cas_fns[@]}"
        add_module ch7_bool "$CRATE_ROOT" "bool-storage.gh,bool.rs,bool-access.rs" \
            bool_round_trip nand_byte borrowed_bool_access shared_bool_view shared_bool_store shared_bool_load
        add_module ch7_bool_byte "$CRATE_ATOMIC" "bool-storage.gh,bool_cas_byte_client.rs" \
            strong_byte weak_byte recovered
    elif [[ $family == rmw ]]; then
        local rmw_fns=()
        for t in "${types[@]}"; do rmw_fns+=("swap_${t}" "rmw_${t}"); done
        add_module ch7_integer "$CRATE_ROOT" "integer-prepare.gh,integer-storage.gh,integer_swap_client.rs,integer_rmw_client.rs" "${rmw_fns[@]}"
        add_module ch7_bool "$CRATE_ROOT" "bool-storage.gh,bool.rs,bool-rmw.rs" \
            bool_round_trip nand_byte borrowed_bool_rmw byte_results shared_bool_nand shared_bool_and
    elif [[ $family == u32 ]]; then
        add_module ch7_owned "$CRATE_ATOMIC" "owned-u32.rs" owned_round_trip storage_type
        add_module ch7_public "$CRATE_ROOT" "u32-storage.gh,u32.rs" \
            round_trip public_round_trip \
            borrowed_from_ptr borrowed_load borrowed_store borrowed_compare_exchange borrowed_compare_exchange_weak \
            borrowed_swap borrowed_fetch_add borrowed_fetch_sub
    elif [[ $family == readonly ]]; then
        cat "$CHECKS/pointer-shape.rs" >> "$CRATE_INTR"
        CRATE_CLIENT_ROOTS+=("intrinsics::ch7_pointer_shape")
        local ro_fns=(
            ro_bool_from_ptr ro_bool_load ro_bool_store ro_bool_compare_exchange ro_bool_compare_exchange_weak
            ro_u32_from_ptr ro_u32_load ro_u32_store ro_u32_compare_exchange ro_u32_compare_exchange_weak
            ro_i64_from_ptr ro_i64_load ro_i64_store ro_i64_compare_exchange ro_i64_compare_exchange_weak
            ro_ptr_from_ptr ro_ptr_load ro_ptr_store ro_ptr_compare_exchange ro_ptr_compare_exchange_weak
            ro_int_store ro_int_compare_exchange ro_int_compare_exchange_weak
            ro_bool_local_round_trip ro_ptr_local_round_trip
            ro_ptr_zero ro_ptr_one ro_ptr_two ro_ptr_three ro_ptr_four
        )
        for t in "${types[@]}"; do ro_fns+=("ro_${t}_local_round_trip"); done
        for t in u8 i16 u16 i32 u64 isize usize; do ro_fns+=("ro_cas_eq_${t}"); done
        if [[ $target == "$ARM" ]]; then ro_fns+=(ro_cas_eq_i128 ro_cas_eq_u128); fi
        local ro_files="readonly-storage.gh,readonly-base.rs"
        if [[ $target == "$ARM" ]]; then ro_files="readonly-storage.gh,readonly-base.rs,readonly-128.rs"; fi
        add_module ch7_readonly "$CRATE_ATOMIC" "$ro_files" "${ro_fns[@]}"
    else
        cat "$CHECKS/pointer-shape.rs" >> "$CRATE_INTR"
        CRATE_CLIENT_ROOTS+=("intrinsics::ch7_pointer_shape")
        local ptr_fns=(exchange zero one two three four slice_metadata reference_metadata)
        if [[ $family == pointer-access ]]; then
            ptr_fns+=(pointer_orders shared_load shared_store shared_strong shared_weak compare_borrowed
                thread_pointer_view thread_pointer_swap thread_pointer_compare_exchange thread_pointer_compare_exchange_weak)
        else
            ptr_fns+=(admit_pointer_operand update_address)
        fi
        add_module ch7_pointer "$CRATE_ROOT" "pointer-view.rs,${family}.rs" "${ptr_fns[@]}"
    fi
}

write_roots_file() {
    local mode=$1
    : > "$CRATE_ROOTFILE"
    local r
    for r in "${CRATE_PROD_ROOTS[@]}"; do printf '%s\n' "$r" >> "$CRATE_ROOTFILE"; done
    if [[ $mode == refine ]]; then
        if [[ $CRATE_FAMILY == access ]]; then
            local bo; bo=$(owner_of "$CRATE_TARGET" bool)
            printf '%s\n%s\n' "${ATOMIC}${bo}::compare_exchange" "${ATOMIC}${bo}::compare_exchange_weak" >> "$CRATE_ROOTFILE"
        elif [[ $CRATE_FAMILY == pointer-rmw ]]; then
            local po; po=$(owner_of "$CRATE_TARGET" "*mut T")
            printf '%s\n%s\n' "${ATOMIC}${po}::fetch_ptr_add" "${ATOMIC}${po}::fetch_ptr_sub" >> "$CRATE_ROOTFILE"
        fi
    elif [[ $mode == verify ]]; then
        for r in "${CRATE_CLIENT_ROOTS[@]}"; do printf '%s\n' "$r" >> "$CRATE_ROOTFILE"; done
    fi
}

run_crate_refine() {
    local label=$1 expected=$2 nmarkers=$3; shift 3
    write_roots_file refine
    local args="$(core_flags_str "$CRATE_TARGET") --vf-rust-mir-exporter:roots=$CRATE_ROOTFILE"
    run_expect "$label" "$expected" "$nmarkers" "$@" -- \
        "$TOOLS/bin/refinement-checker" --verbose 0 --rustc-args "$args" "$CORE/lib.rs" "$CRATE_ROOT"
}

run_crate_verifast() {
    local allow_dead=$1 label=$2 expected=$3 nmarkers=$4; shift 4
    write_roots_file verify
    local args="$(core_flags_str "$CRATE_TARGET") --vf-rust-mir-exporter:roots=$CRATE_ROOTFILE"
    if [[ $CRATE_PANIC -eq 1 ]]; then
        args+=" --vf-rust-mir-exporter:atomic-literal-panic"
    fi
    args+=" --vf-rust-mir-exporter:scope-report=$CRATE_REPORT"
    local cmd=("${VF_BASE[@]}")
    if [[ $allow_dead -eq 1 ]]; then cmd+=(-allow_dead_code); fi
    cmd+=(-rustc_args "$args" "$CRATE_ROOT")
    run_expect "$label" "$expected" "$nmarkers" "$@" -- "${cmd[@]}"
}

check_dead_swap() {
    if [[ $CRATE_FAMILY == rmw ]]; then
        run_crate_verifast 0 "$CRATE_TARGET target-constant swap" 1 1 ": dead code"
        cp "$LAST_LOG" "$WORK/dead.log"
        awk '
            FNR == NR {
                if ($0 ~ /^    pub const fn swap\(&self, val: bool,/) { fn++ ; in_swap=1 }
                if (in_swap && /^        if EMULATE_ATOMIC_BOOL \{$/) first=FNR
                if (in_swap && /^        } else \{$/) middle=FNR
                if (in_swap && middle && /^        }$/) last=FNR
                if (in_swap && /^    }$/) in_swap=0
                next
            }
            /error:|Fatal error|Detected an inconsistency|panicked at/ { bad=1 }
            /: dead code$/ {
                count++
                if (!match($0, /\/sync\/atomic\.rs\([0-9]+,[0-9]+(-([0-9]+,)?[0-9]+)?\): dead code$/)) { bad=1; next }
                coords=substr($0,RSTART+length("/sync/atomic.rs("))
                sub(/\): dead code$/, "", coords)
                split(coords, ends, "-")
                split(ends[1], start, ",")
                split(ends[2], finish, ",")
                a=start[1]+0; b=(finish[2]!="" ? finish[1]+0 : a)
                if (a==first && b==last) header++
                else if (a>first && b<middle) arm++
                else {print "unexpected dead range " coords > "/dev/stderr"; bad=1}
            }
            END {
                if (fn!=1 || !(first<middle && middle<last) || header!=1 || !arm || bad) exit 1
                print count " dead-code diagnostics matched the target-constant swap branch"
            }
        ' "$CRATE_ATOMIC" "$WORK/dead.log"
    fi
}

build_platform_runtime() {
    PLAT="$WORK/platform"
    rm -rf "$PLAT"
    cp -a "$TOOLS/tests/rust/unverified/platform" "$PLAT"
    cp "$PROOF/platform.Cargo.lock" "$PLAT/Cargo.lock"

    # Build a clean runtime-library copy with verified pinned backtrace/src.
    RUNTIME_LIB="$WORK/runtime-library"
    rm -rf "$RUNTIME_LIB"
    mkdir -p "$RUNTIME_LIB"
    git -C "$LIB" ls-files -z -- . > "$WORK/runtime-lib-files.nul"
    while IFS= read -r -d '' rel; do
        if [[ $rel == backtrace ]]; then continue; fi
        mkdir -p "$RUNTIME_LIB/$(dirname "$rel")"
        cp -a "$LIB/$rel" "$RUNTIME_LIB/$rel"
    done < "$WORK/runtime-lib-files.nul"

    local bt="$SYSROOT/lib/rustlib/src/rust/library/backtrace"
    local bt_sha
    bt_sha=$(LC_ALL=C tar --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner \
        --mode='u=rwX,go=rX,a-s' --format=gnu -cf - -C "$bt/src" . | sha256sum | cut -d' ' -f1)
    if [[ $bt_sha != "$BACKTRACE_TAR_SHA" ]]; then
        echo "Unexpected pinned backtrace source digest: $bt_sha" >&2
        exit 1
    fi
    local bt_link
    bt_link=$(git -C "$LIB" ls-files --stage backtrace | awk '{print $1, $2}')
    if [[ $bt_link != "$BACKTRACE_GITLINK" ]]; then
        echo "backtrace gitlink changed: $bt_link" >&2
        exit 1
    fi
    ln -s "$bt" "$RUNTIME_LIB/backtrace"

    PLATFORM_CARGO=(
        env "__CARGO_TESTS_ONLY_SRC_ROOT=$RUNTIME_LIB" CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0
        cargo "$TC" build -j1 --locked -Zbuild-std=std,panic_unwind --target "$HOST"
        --manifest-path "$PLAT/Cargo.toml" --target-dir "$WORK/platform-target" --message-format=json
    )
    run_expect "build platform with repository core" 0 0 -- "${PLATFORM_CARGO[@]}"

    local core_uri="path+file://${RUNTIME_LIB}/core#"
    grep '^{' "$LAST_LOG" > "$WORK/cargo.json"
    jq -e --arg uri "$core_uri" '
        select(.reason == "compiler-artifact" and .target.name == "core" and (.package_id | startswith($uri)))
    ' "$WORK/cargo.json" >/dev/null

    THREAD_FLAGS="$WORK/thread.flags"
    {
        jq -r '
            select(.reason == "compiler-artifact") | .filenames[]
            | select(endswith(".so") or endswith(".rmeta"))
            | sub("/[^/]+$"; "")
        ' "$WORK/cargo.json" | sort -u | sed 's/^/-Ldependency=/'
        local name meta
        for name in platform compiler_builtins core; do
            meta=$(jq -r --arg n "$name" '
                select(.reason == "compiler-artifact" and .target.name == $n)
                | .filenames[] | select(endswith(".rmeta"))
            ' "$WORK/cargo.json")
            if [[ $(wc -l <<< "$meta") -ne 1 || -z $meta ]]; then
                echo "Expected unique .rmeta for $name" >&2
                exit 1
            fi
            printf -- '--extern=%s=%s\n' "$name" "$meta"
        done
    } > "$THREAD_FLAGS"

    prepare_thread_vf_bin() {
        local bin_dir=$1 extra_spec=$2
        rm -rf "$bin_dir"
        cp -a "$TOOLS/bin" "$bin_dir"
        local spec="$bin_dir/rust/std/lib.rsspec"
        replace_one "$spec" $'enum Ordering {\n            Relaxed,\n            SeqCst\n        }' \
            'enum Ordering { Relaxed, Release, Acquire, AcqRel, SeqCst }'
        replace_one "$spec" '                    Ordering::Relaxed => false,' \
            $'                    Ordering::Relaxed => false,\n                    Ordering::Release => false,\n                    Ordering::Acquire => false,\n                    Ordering::AcqRel => false,'
        cat "$extra_spec" >> "$spec"
    }

    THREAD_BIN="$WORK/bin"
    prepare_thread_vf_bin "$THREAD_BIN" "$WORK/interfaces.rsspec"
    THREAD_VF=(
        "$THREAD_BIN/verifast" -shared -verbose 1
        -rustc_arg "@$THREAD_FLAGS"
        -rustc_args "--edition=2024 -Cpanic=unwind -Cdebug-assertions=no"
        -extern_spec "platform=$PLAT/spec/lib.rsspec"
    )

    RO_THREAD_BIN="$WORK/bin-readonly"
    prepare_thread_vf_bin "$RO_THREAD_BIN" "$WORK/readonly.rsspec"
    RO_THREAD_VF=(
        "$RO_THREAD_BIN/verifast" -shared -verbose 1
        -rustc_arg "@$THREAD_FLAGS"
        -rustc_args "--edition=2024 -Cpanic=unwind -Cdebug-assertions=no"
        -extern_spec "platform=$PLAT/spec/lib.rsspec"
    )
}

build_pointer_spec() {
    local lib="$TOOL_TESTS/pointer_lib.rs"
    local spec="$WORK/pointer.rsspec"
    awk '
        BEGIN { print "struct Slot<T>;" }
        /^impl<T> / {
            ty = $0
            getline sig
            c1 = ""; c2 = ""; c3 = ""
            getline c1; getline c2; getline c3
            sub(/^    pub /, "", sig)
            print ty
            print sig ";"
            print c1
            print c2
            print c3
            print "}"
            count++
        }
        END { if (count != 2) exit 2 }
    ' "$lib" > "$spec"
    POINTER_SPEC="$spec"
}
