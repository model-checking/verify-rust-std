#!/usr/bin/env bash
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
bash "$here/check-sources.sh"
tools=$(bash "$here/build-linux-tools.sh")
export LD_LIBRARY_PATH="$tools/bin${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0 RAYON_NUM_THREADS=1 MALLOC_ARENA_MAX=2
ulimit -S -v 8388608

# shellcheck source=checks/common.sh
source "$here/checks/common.sh"
init_env "$here" "$tools" "$work"

"$CHECK_MIR" patch-audit "$PROOF/verifast-core.patch" "$PROOF/TRUSTED-BASE.md"

run_positive_tool_tests() {
    local folder="$TOOL_TESTS"
    local root_file="$WORK/diff-roots.txt"
    local target export flags model

    for target in "$HOST" "$ARM"; do
        model="(target: $target (LP64))"
        local layout_rlib="$WORK/liblayout_provider-${target}.rlib"
        run_expect "compile $target external layout provider" 0 0 -- \
            rustc "$TC" --edition=2024 "--target=$target" --crate-name=layout_provider \
            --crate-type=rlib "$folder/external_layout.rs" -o "$layout_rlib"

        for export in normal scoped; do
            flags="--edition=2024 --target=$target"
            if [[ $export == scoped ]]; then
                flags+=" --vf-rust-mir-exporter:roots=$root_file"
            fi

            printf 'client\n' > "$root_file"
            run_expect "external_array_client $target $export plain [u8; N]" 0 3 \
                "0 errors found" "$model" "Verifying function 'client'" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" \
                -extern_spec "layout_provider=$folder/external_layout.rsspec" \
                -rustc_arg "--extern=layout_provider=$layout_rlib" \
                "$folder/external_array_client.rs"

            printf 'round_trip\n' > "$root_file"
            run_expect "projection_recursion $target $export" 0 3 \
                "0 errors found" "$model" "Verifying function 'round_trip'" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" "$folder/projection_recursion.rs"

            printf 'projection_client\nborrow_bytes\n' > "$root_file"
            run_expect "generic_projection $target $export" 0 4 \
                "0 errors found" "$model" "Verifying function 'projection_client'" "Verifying function 'borrow_bytes'" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" "$folder/generic_projection.rs"

            printf 'send_client\nsync_client\nfield_traits\n' > "$root_file"
            run_expect "auto_traits $target $export" 0 5 \
                "0 errors found" "$model" "Verifying function 'send_client'" "Verifying function 'sync_client'" "Verifying function 'field_traits'" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" "$folder/auto_traits.rs"

            printf 'compare\n' > "$root_file"
            run_expect "wide_pointer_comparison $target $export thin *const" 0 3 \
                "0 errors found" "$model" "Verifying function 'compare'" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" -rustc_arg "--cfg=thin" "$folder/wide_pointer_comparison.rs"
            run_expect "wide_pointer_comparison $target $export thin *mut" 0 3 \
                "0 errors found" "$model" "Verifying function 'compare'" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" -rustc_arg "--cfg=thin" -rustc_arg "--cfg=mutable" "$folder/wide_pointer_comparison.rs"
        done
    done

    run_expect "ordering.rs" 0 2 "0 errors found" "Verifying function 'store_relaxed'" -- \
        "${VF_BASE[@]}" -rustc_arg "--edition=2021" "$folder/ordering.rs"
    run_expect "macro_expansion.rs" 0 2 "0 errors found" "Verifying function 'Atomic::<u32>::expansion'" -- \
        "${VF_BASE[@]}" -skip_specless_fns -rustc_arg "--edition=2021" "$folder/macro_expansion.rs"
    run_expect "drop.rs" 0 2 "0 errors found" "Verifying function 'finish'" -- \
        "${VF_BASE[@]}" -rustc_arg "--edition=2021" "$folder/drop.rs"

    printf 'concrete_value\n' > "$WORK/trait-roots.txt"
    run_expect "concrete trait override" 0 2 "Verifying function 'concrete_value'" "0 errors found" -- \
        "${VF_BASE[@]}" -rustc_args "--edition=2024 --vf-rust-mir-exporter:roots=$WORK/trait-roots.txt --vf-rust-mir-exporter:scope-report=$WORK/trait-scope.tsv" \
        "$folder/trait_dispatch.rs"
    "$CHECK_MIR" edge-check "$WORK/trait-scope.tsv" "concrete_value" "{impl#0}::value" "-" 1

    run_expect "panicking destructor" 0 0 -- \
        rustc "$TC" --test --edition=2021 "$folder/drop.rs" -o "$WORK/destructor"
    run_expect "destructor unwind observed" 0 1 "1 passed" -- "$WORK/destructor"

    build_pointer_spec
    local rlib="$WORK/libslot_flags.rlib"
    for target in "$HOST" "$ARM"; do
        model="(target: $target (LP64))"
        flags="--edition=2024 --target=$target"
        run_expect "$target pointer qualifier provider" 0 4 \
            "$model" "0 errors found" "Slot::<*mut T>::tag" "Slot::<*const T>::tag" -- \
            "${VF_BASE[@]}" -rustc_args "$flags --crate-name slot_flags" "$folder/pointer_lib.rs"
        run_expect "$target compile pointer qualifier provider" 0 0 -- \
            rustc "$TC" "--target=$target" --crate-type=rlib --crate-name=slot_flags "$folder/pointer_lib.rs" -o "$rlib"
        run_expect "$target qualified external calls" 0 4 \
            "$model" "0 errors found" "mut_client" "const_client" -- \
            "${VF_BASE[@]}" -rustc_args "$flags --extern slot_flags=$rlib" \
            -extern_spec "slot_flags=$POINTER_SPEC" "$folder/pointer_client.rs"
    done

    run_expect "byte range and CAS effects" 0 7 \
        "0 errors found" \
        "Verifying function 'aligned_gap'" \
        "Verifying function 'same_width'" \
        "Verifying function 'nested_on_grid'" \
        "Verifying function 'ordinary_byte'" \
        "Verifying function 'different_widths'" \
        "Verifying function 'integer_pair'" -- \
        "${VF_BASE[@]}" -rustc_arg "--edition=2024" "$CHECKS/ranges.rs"

    run_expect "overlapping byte separation" 0 12 \
        "0 errors found" \
        "Verifying function 'atomic_storage_excludes_byte'" \
        "Verifying function 'sealed_word_excludes_byte'" \
        "Verifying function 'outstanding_client_excludes_byte'" \
        "Verifying function 'two_open_clients_exclude_byte'" \
        "Verifying function 'word_excludes_overlapping_access'" \
        "Verifying function 'disjoint_word'" \
        "Verifying function 'storage_round_trip'" \
        "Verifying function 'recovered_byte_write_read'" \
        "Verifying function 'readonly_atomic_excludes_ordinary_write'" \
        "Verifying function 'ordinary_read_excludes_writable_atomic'" \
        "Verifying function 'readonly_coexists_with_ordinary_read'" -- \
        "${VF_BASE[@]}" "$CHECKS/storage.rs"
}

run_positive_tool_tests
build_safety_macro
: > "$WORK/interfaces.rsspec"

for target in "$HOST" "$ARM"; do
    dump_original_mir "$target"
    records="$WORK/records-${target}"
    mkdir -p "$records"

    for family in "${FAMILIES[@]}"; do
        setup_crate "$target" "$family"
        run_crate_refine "$target $family refinement" 0 1 "No refinement errors found"
        attach_clients
        check_dead_swap
        allow_dead=0
        if [[ $family == rmw ]]; then allow_dead=1; fi
        run_crate_verifast "$allow_dead" "$target $family proofs" 0 2 \
            "0 errors found" "(target: $target (LP64))"

        sed -n "s/.*Verifying function '\([^']*\)'.*/\1/p" "$LAST_LOG" | sort -u > "$records/${family}.fns"
        cp "$CRATE_REPORT" "$records/${family}.tsv"

        {
            printf '%s\n' "${CRATE_WANTED[@]}" "${CRATE_CLIENT_ROOTS[@]}"
            if [[ $family == u32 ]]; then
                printf '%s\n' "${ATOMIC}Atomic_share_full" "${ATOMIC}Atomic_drop"
            fi
        } | sort -u > "$WORK/wanted.txt"
        missing=$(comm -23 "$WORK/wanted.txt" "$records/${family}.fns")
        if [[ -n $missing ]]; then
            echo "Missing checked functions in $target $family:" >&2
            printf '%s\n' "$missing" >&2
            exit 1
        fi

        if [[ $family == readonly ]]; then
            dump_witness_mir
            ro_out="$WORK/readonly-${target}.rsspec"
            if [[ $target == "$HOST" ]]; then ro_out="$WORK/readonly.rsspec"; fi
            "$CHECK_MIR" thread-spec "$family" "$CRATE_SRC" "$WORK/owners-${target}.tsv" \
                "$CRATE_REPORT" "$CHECKS/pointer-shape.rs" "$CRATE_WITNESS_MIR" "$WORK/${target}-mir" > "$ro_out"
        elif [[ $target == "$HOST" && $family != pointer-rmw ]]; then
            dump_witness_mir
            "$CHECK_MIR" thread-spec "$family" "$CRATE_SRC" "$WORK/owners-${target}.tsv" \
                "$CRATE_REPORT" "$CHECKS/pointer-shape.rs" "$CRATE_WITNESS_MIR" >> "$WORK/interfaces.rsspec"
        fi
    done

    "$CHECK_MIR" inventory "$target" "$WORK/${target}-mir" "$WORK/owners-${target}.tsv" \
        "$records" "$PROOF" "$BOOK"
done

build_platform_runtime
mkdir -p "$PLAT/examples"

verify_thread_client() {
    local name=$1 parents=$2; shift 2
    local fixture="$CHECKS/threads/${name}.rs"
    local markers=("0 errors found")
    local p
    IFS=',' read -r -a parent_list <<< "$parents"
    for p in "${parent_list[@]}"; do
        markers+=("Verifying function '$p'")
    done
    local vf_cmd=("${THREAD_VF[@]}")
    if [[ $name == readonly ]]; then
        vf_cmd=("${RO_THREAD_VF[@]}")
    fi
    run_expect "$name two-worker proof" 0 "${#markers[@]}" "${markers[@]}" -- \
        "${vf_cmd[@]}" "$fixture"
    local ir="$WORK/${name}.ll"
    run_expect "$name platform boundary MIR lowering" 0 0 -- \
        rustc "$TC" "@$THREAD_FLAGS" --edition=2024 -Cpanic=unwind -Cdebug-assertions=no \
        -Csymbol-mangling-version=v0 --crate-type=rlib --emit=llvm-ir -o "$ir" "$fixture"
    "$CHECK_MIR" check-ir "$ir" "$@"
    cp "$fixture" "$PLAT/examples/${name}.rs"
}

verify_thread_client u32 borrowed_pair fork_boundary:fork_joinable join_boundary:join
verify_thread_client boolean bool_pair fork_bool:fork_joinable join_bool:join
verify_thread_client pointer pointer_pair fork_pointer:fork_joinable join_pointer:join
verify_thread_client width width_pair fork16:fork_joinable fork8:fork_joinable join_width:join
verify_thread_client readonly bool_readonly_pair,u32_readonly_pair,i64_readonly_pair,ptr_readonly_pair \
    fork_ro_bool:fork_joinable fork_plain_u8:fork_joinable fork_ro_u32:fork_joinable fork_plain_u32:fork_joinable \
    fork_ro_i64:fork_joinable fork_plain_i64:fork_joinable fork_ro_ptr:fork_joinable fork_plain_ptr:fork_joinable join_ro:join

cp "$CHECKS/threads/runtime.rs" "$PLAT/examples/atomic_clients.rs"
run_expect "link POSIX clients" 0 0 -- "${PLATFORM_CARGO[@]}" --example atomic_clients
run_expect "execute POSIX clients" 0 1 "worker pairs passed" -- \
    "$WORK/platform-target/$HOST/debug/examples/atomic_clients"
