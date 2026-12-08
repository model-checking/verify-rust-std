#!/usr/bin/env bash
set -euo pipefail

here=$(cd "$(dirname "$0")/../atomic.rs" && pwd)
bash "$here/check-sources.sh"
tools=$(bash "$here/build-linux-tools.sh")
export LD_LIBRARY_PATH="$tools/bin${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0 RAYON_NUM_THREADS=1 MALLOC_ARENA_MAX=2
ulimit -S -v 8388608

# shellcheck source=../atomic.rs/checks/common.sh
source "$here/checks/common.sh"
init_env "$here" "$tools" "$work"

"$CHECK_MIR" patch-audit "$PROOF/verifast-core.patch" "$PROOF/TRUSTED-BASE.md"

PROJ_ERR="Unsupported associated-type projection: "
ERASED_ERR="Unsupported erased Rust type in projection or generic substitution"

run_negative_tool_tests() {
    local folder="$TOOL_TESTS"
    local root_file="$WORK/diff-roots.txt"
    local target export flags model native

    for target in "$HOST" "$ARM"; do
        model="(target: $target (LP64))"
        local layout_rlib="$WORK/liblayout_provider-${target}.rlib"
        local direct_rlib="$WORK/libdirect_assoc-${target}.rlib"
        run_expect "compile $target external layout provider" 0 0 -- \
            rustc "$TC" --edition=2024 "--target=$target" --crate-name=layout_provider \
            --crate-type=rlib "$folder/external_layout.rs" -o "$layout_rlib"
        run_expect "compile $target direct associated constant" 0 0 -- \
            rustc "$TC" --edition=2024 "--target=$target" --crate-name=layout_provider \
            --crate-type=rlib "$folder/external_assoc_const.rs" -o "$direct_rlib"

        for export in normal scoped; do
            flags="--edition=2024 --target=$target"
            if [[ $export == scoped ]]; then
                flags+=" --vf-rust-mir-exporter:roots=$root_file"
            fi
            native=0
            if [[ $target == "$HOST" && $export == normal ]]; then native=1; fi

            # 1. Consolidated local user-trait projections (projections.rs)
            local proj="$folder/projections.rs"
            printf 'case::client\n' > "$root_file"
            for item in "case_slot:Kind::Storage" "case_nested_trait:case::NestedKind::Storage"; do
                local cfg=${item%%:*} diag=${item#*:}
                run_expect "projections $cfg $target $export rejects result == 4" 1 1 "${PROJ_ERR}${diag}" -- \
                    "${VF_BASE[@]}" -rustc_args "$flags" -rustc_arg "--cfg=$cfg" "$proj"
                if [[ $native -eq 1 ]]; then
                    run_expect "compile projections $cfg counterexample" 0 0 -- \
                        rustc "$TC" --edition=2024 --test "--cfg=$cfg" "$proj" -o "$WORK/proj-test"
                    run_expect "native projections $cfg returns 1" 0 1 "1 passed" -- "$WORK/proj-test"
                fi
            done

            for item in \
                "case_field::direct" \
                "case_body::direct" \
                "case_body:two_hop:two-hop" \
                "case_param::direct" \
                "case_mapped::direct" \
                "case_mapped:two_hop:two-hop"
            do
                IFS=: read -r cfg sub label_kind <<< "$item"
                if [[ $cfg == case_body ]]; then
                    printf 'case::client\ncase::outer\n' > "$root_file"
                else
                    printf 'case::client\n' > "$root_file"
                fi
                local extra_vf=() extra_rc=()
                if [[ -n $sub ]]; then
                    extra_vf=(-rustc_arg "--cfg=$sub")
                    extra_rc=("--cfg=$sub")
                fi
                run_expect "projections $cfg $target $export rejects $label_kind tail projection" 1 1 "${PROJ_ERR}Kind::Storage" -- \
                    "${VF_BASE[@]}" -rustc_args "$flags" -rustc_arg "--cfg=$cfg" "${extra_vf[@]}" "$proj"
                if [[ $native -eq 1 ]]; then
                    run_expect "compile projections $cfg $label_kind" 0 0 -- \
                        rustc "$TC" --edition=2024 --test "--cfg=$cfg" "${extra_rc[@]}" "$proj" -o "$WORK/proj-offsets"
                    run_expect "native projections $cfg $label_kind has offsets 1 and 4" 0 1 "1 passed" -- "$WORK/proj-offsets"
                elif [[ $target != "$HOST" && $export == normal ]]; then
                    run_expect "rustc $target checks projections $cfg $label_kind offsets 1 and 4" 0 0 -- \
                        rustc "$TC" --edition=2024 "--target=$target" --test --emit=metadata \
                        "--cfg=$cfg" "${extra_rc[@]}" "$proj" -o "$WORK/proj-offsets.rmeta"
                fi
            done

            printf 'case::client\n' > "$root_file"
            run_expect "projections case_field_sync $target $export rejects direct fields" 1 1 "${PROJ_ERR}Kind::Storage" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" -rustc_arg "--cfg=case_field_sync" "$proj"
            run_expect "projections case_field_sync $target $export rejects nested fields" 1 1 "${PROJ_ERR}Kind::Storage" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" -rustc_arg "--cfg=case_field_sync" -rustc_arg "--cfg=nested" "$proj"
            if [[ $export == normal ]]; then
                run_expect "rustc $target accepts Sync for projected u8" 0 0 -- \
                    rustc "$TC" --edition=2024 "--target=$target" --test --emit=metadata \
                    --cfg=case_field_sync "$proj" -o "$WORK/proj-sync.rmeta"
                run_expect "rustc $target rejects Sync for projected UnsafeCell" 1 3 \
                    "error[E0277]" "UnsafeCell<u8>" "require_sync::<Slot<*const u8>>()" -- \
                    rustc "$TC" --edition=2024 "--target=$target" --test --emit=metadata \
                    --cfg=case_field_sync --cfg=bad_sync "$proj" -o "$WORK/proj-sync.rmeta"
            fi

            run_expect "projections case_const $target $export rejects const projection registration" 1 1 "${PROJ_ERR}case::ConstKind::Output" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" -rustc_arg "--cfg=case_const" "$proj"
            run_expect "projections case_const $target $export rejects projection in MIR constant" 1 1 "${PROJ_ERR}case::ConstKind::Output" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" -rustc_arg "--cfg=case_const" -rustc_arg "--cfg=mir_operand" "$proj"

            # 2. External layout, foreign fake-core projections, AliasTyKind & ConstKind controls
            local ext_client="$folder/external_layout_client.rs"
            local ext_array="$folder/external_array_client.rs"
            printf 'client\n' > "$root_file"
            run_expect "external_array_client $target $export plain [u8; N]" 0 3 \
                "0 errors found" "$model" "Verifying function 'client'" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" \
                -extern_spec "layout_provider=$folder/external_layout.rsspec" \
                -rustc_arg "--extern=layout_provider=$layout_rlib" "$ext_array"
            run_expect "external_array_client $target $export rejects opaque return type" 1 1 \
                "Unsupported type alias in MIR export: impl core::marker::Copy" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" \
                -extern_spec "layout_provider=$folder/external_layout.rsspec" \
                -rustc_arg "--extern=layout_provider=$layout_rlib" -rustc_arg "--cfg=opaque_result" "$ext_array"

            printf 'foreign::client\n' > "$root_file"
            for carrier in ext_field ext_bound ext_inherited; do
                run_expect "external_layout_client $target $export rejects $carrier" 1 2 \
                    "$PROJ_ERR" "ptr::metadata::Pointee::Metadata" -- \
                    "${VF_BASE[@]}" -rustc_args "$flags" \
                    -rustc_arg "--extern=layout_provider=$layout_rlib" -rustc_arg "--cfg=$carrier" "$ext_client"
            done
            run_expect "external_layout_client $target $export rejects ext_erased" 1 2 \
                "$ERASED_ERR" "UnsafeCell" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" \
                -rustc_arg "--extern=layout_provider=$layout_rlib" -rustc_arg "--cfg=ext_erased" "$ext_client"

            printf 'layout_case::client\n' > "$root_file"
            local alias_err="Unsupported type alias in MIR export: layout_provider::"
            local const_err="Unsupported constant in MIR export:"
            for spec_case in \
                "inherent|${alias_err}Bridge<|>::Repr" \
                "opaque|${alias_err}Hidden<|Hidden<" \
                "width|${const_err}|Width::{constant#" \
                "associated|${const_err}|Associated::{constant#" \
                "direct|${const_err}|as layout_provider::Kind>::N" \
                "fixed|Unsupported anonymous constant body in MIR export:|Fixed::0::{constant#"
            do
                IFS='|' read -r ccase m1 m2 <<< "$spec_case"
                local ext_rlib="$layout_rlib"
                if [[ $ccase == direct ]]; then ext_rlib="$direct_rlib"; fi
                run_expect "external_layout_client $target $export rejects $ccase" 1 2 "$m1" "$m2" -- \
                    "${VF_BASE[@]}" -rustc_args "$flags" \
                    -extern_spec "layout_provider=$folder/external_layout.rsspec" \
                    -rustc_arg "--extern=layout_provider=$ext_rlib" -rustc_arg "--cfg=$ccase" "$ext_client"
                if [[ $export == normal ]]; then
                    local offsets="1 and 4" eq="false"
                    if [[ $ccase == fixed ]]; then offsets="1 and 1"; eq="true"; fi
                    if [[ $native -eq 1 ]]; then
                        run_expect "rustc $target $ccase offsets $offsets" 0 0 -- \
                            rustc "$TC" --edition=2024 --test "--target=$target" \
                            "--extern=layout_provider=$ext_rlib" "--cfg=$ccase" "$ext_client" -o "$WORK/ext-layout"
                        run_expect "native $ccase tail equality is $eq" 0 2 "compare_tails ... ok" "1 passed" -- \
                            "$WORK/ext-layout"
                    else
                        run_expect "rustc $target $ccase offsets $offsets" 0 0 -- \
                            rustc "$TC" --edition=2024 --test "--target=$target" \
                            "--extern=layout_provider=$ext_rlib" "--cfg=$ccase" "$ext_client" \
                            --emit=metadata -o "$WORK/ext-layout.rmeta"
                    fi
                fi
            done

            # 3. projection_recursion.rs (Atomic<*const T> rejected by rustc)
            printf 'round_trip\n' > "$root_file"
            run_expect "projection_recursion $target $export" 0 3 \
                "0 errors found" "$model" "Verifying function 'round_trip'" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" "$folder/projection_recursion.rs"
            if [[ $export == normal ]]; then
                local mut_rec="$WORK/projection_recursion.rs"
                sed 's/Atomic<\*mut T>/Atomic<*const T>/g' "$folder/projection_recursion.rs" > "$mut_rec"
                run_expect "rustc $target rejects Atomic<*const T>" 1 3 \
                    "error[E0277]" "AtomicPrimitive" "*const T" -- \
                    rustc "$TC" --edition=2024 "--target=$target" --crate-type=lib --emit=metadata \
                    -o "$WORK/atomic-const.rmeta" "$mut_rec"
            fi

            # 4. generic_projection.rs (erased types, metadata bounds, callsite ghost overrides)
            printf 'projection_client\nborrow_bytes\n' > "$root_file"
            run_expect "generic_projection $target $export" 0 4 \
                "0 errors found" "$model" "Verifying function 'projection_client'" "Verifying function 'borrow_bytes'" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" "$folder/generic_projection.rs"
            local mut_gen="$WORK/generic_projection.rs"
            cp "$folder/generic_projection.rs" "$mut_gen"
            replace_one "$mut_gen" "ens result == 1;" "ens result == 4;"
            run_expect "generic_projection $target $export rejects wrong generic result" 1 3 \
                "Verifying function 'projection_client'" "error: Cannot prove" "ens result == 4;" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" "$mut_gen"

            for pair in \
                "function pointer|inspect::<*const fn(u8)>(0 as *const _)" \
                "UnsafeCell|inspect::<*const core::cell::UnsafeCell<u8>>(0 as *const _)" \
                "ManuallyDrop|inspect::<*const core::mem::ManuallyDrop<u8>>(0 as *const _)" \
                "function item|inspect(projection_client)" \
                "closure|inspect(|| ())"
            do
                IFS='|' read -r ename ecall <<< "$pair"
                cp "$folder/generic_projection.rs" "$mut_gen"
                replace_one "$mut_gen" "inspect::<u8>(0)" "$ecall"
                run_expect "generic_projection $target $export rejects erased $ename" 1 1 "$ERASED_ERR" -- \
                    "${VF_BASE[@]}" -rustc_args "$flags" "$mut_gen"
            done

            for pair in \
                "receiver|*const core::cell::UnsafeCell<P>: core::ptr::Pointee<Metadata = ()>" \
                "right-hand side|P: core::ptr::Pointee<Metadata = fn()>"
            do
                IFS='|' read -r bname bound <<< "$pair"
                { printf '#![feature(ptr_metadata)]\n'; cat "$folder/generic_projection.rs"; } > "$mut_gen"
                replace_one "$mut_gen" "fn borrow_bytes(buffer: *const u8, length: usize)" \
                    "fn borrow_bytes<P>(buffer: *const u8, length: usize) where $bound"
                run_expect "generic_projection $target $export rejects erased metadata $bname" 1 1 "$ERASED_ERR" -- \
                    "${VF_BASE[@]}" -rustc_args "$flags" "$mut_gen"
            done

            for pair in \
                "type|inspect::<u8>(0)|inspect::<u8>/*@::<u32>@*/(0)" \
                "const|count::<1>(1)|count::<1>/*@::<2>@*/(1)"
            do
                IFS='|' read -r gname gcall gann <<< "$pair"
                cp "$folder/generic_projection.rs" "$mut_gen"
                replace_one "$mut_gen" "$gcall" "$gann"
                run_expect "generic_projection $target $export rejects ghost $gname override" 1 2 \
                    "Only lifetimes may be supplied at a Rust call. Use _ for MIR type and const arguments." "$gann" -- \
                    "${VF_BASE[@]}" -rustc_args "$flags" "$mut_gen"
                if [[ $native -eq 1 ]]; then
                    run_expect "compile ghost $gname override" 0 0 -- \
                        rustc "$TC" --edition=2024 --test "$mut_gen" -o "$WORK/ghost-override"
                    run_expect "native ghost $gname override returns 1" 0 1 "1 passed" -- "$WORK/ghost-override"
                fi
            done

            # 5. auto_traits.rs (call-only !Send/!Sync + UnsafeCell structural + explicit unsafe impl)
            local auto="$folder/auto_traits.rs"
            local mut_auto="$WORK/auto_traits.rs"
            printf 'send_client\nsync_client\nfield_traits\n' > "$root_file"
            run_expect "auto_traits $target $export" 0 5 \
                "0 errors found" "$model" "Verifying function 'send_client'" "Verifying function 'sync_client'" "Verifying function 'field_traits'" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" "$auto"

            for pair in \
                "send_client|is_Sync(typeid(Local))|is_Send(typeid(Local))" \
                "sync_client|is_Send(typeid(SyncLocal))|is_Sync(typeid(SyncLocal))"
            do
                IFS='|' read -r client old_t new_t <<< "$pair"
                cp "$auto" "$mut_auto"
                replace_one "$mut_auto" "$old_t" "$new_t"
                run_expect "auto_traits $target $export rejects $new_t" 1 3 \
                    "Verifying function '$client'" "error: Cannot prove" "$new_t == true;" -- \
                    "${VF_BASE[@]}" -rustc_args "$flags" "$mut_auto"
            done

            local assert_line
            assert_line=$(grep -n -F '//@ assert is_Sync(typeid(Plain)) == true;' "$auto" | cut -d: -f1)
            for claim in \
                "is_Sync(typeid(Wrapped)) == is_Sync(typeid(Plain))" \
                "is_Sync(typeid(Wrapped)) == true" \
                "is_Sync(typeid(Explicit)) == false" \
                "is_Sync(typeid(Explicit)) == true" \
                "is_Send(typeid(Explicit)) == false" \
                "is_Send(typeid(Explicit)) == true"
            do
                cp "$auto" "$mut_auto"
                replace_one "$mut_auto" "//@ assert is_Sync(typeid(Plain)) == true;" "//@ assert $claim;"
                run_expect "auto_traits $target $export rejects $claim" 1 3 \
                    "Verifying function 'field_traits'" "error: Assertion might not hold." "$claim" -- \
                    "${VF_BASE[@]}" -rustc_args "$flags" "$mut_auto"
                "$CHECK_MIR" check-line-diag "$LAST_LOG" "$mut_auto" "$assert_line" error
            done

            if [[ $export == normal ]]; then
                run_expect "rustc $target accepts field trait bounds" 0 0 -- \
                    rustc "$TC" --edition=2024 "--target=$target" --test --emit=metadata \
                    -o "$WORK/field-traits.rmeta" "$auto"
                cp "$auto" "$mut_auto"
                replace_one "$mut_auto" "sync::<Plain>();" \
                    $'sync::<Direct>();\n    sync::<Wrapped>();\n    sync::<Nested>();\n    send::<ConstPtr>();\n    sync::<ConstPtr>();\n    send::<MutPtr>();\n    sync::<MutPtr>();'
                run_expect "rustc $target rejects seven invalid field trait bounds" 1 8 \
                    "error[E0277]" "sync::<Direct>();" "sync::<Wrapped>();" "sync::<Nested>();" \
                    "send::<ConstPtr>();" "sync::<ConstPtr>();" "send::<MutPtr>();" "sync::<MutPtr>();" -- \
                    rustc "$TC" --edition=2024 "--target=$target" --test --emit=metadata \
                    -o "$WORK/field-traits.rmeta" "$mut_auto"
            fi

            # 6. wide_pointer_comparison.rs
            local wide="$folder/wide_pointer_comparison.rs"
            local mut_wide="$WORK/wide_pointer_comparison.rs"
            local wdiag="Raw pointer comparison requires a proven thin pointee"
            printf 'compare\n' > "$root_file"
            for qual in const mut; do
                local qvf=() qrc=()
                if [[ $qual == mut ]]; then qvf=(-rustc_arg "--cfg=mutable"); qrc=(--cfg=mutable); fi
                run_expect "wide_pointer_comparison $target $export thin *$qual" 0 3 \
                    "0 errors found" "$model" "Verifying function 'compare'" -- \
                    "${VF_BASE[@]}" -rustc_args "$flags" -rustc_arg "--cfg=thin" "${qvf[@]}" "$wide"
                local op
                for op in "<" "<=" ">" ">=" "==" "!="; do
                    cp "$wide" "$mut_wide"
                    replace_one "$mut_wide" "{ a < b }" "{ a $op b }"
                    run_expect "wide_pointer_comparison $target $export rejects *$qual [u8] $op" 1 2 \
                        "$wdiag" "{ a $op b }" -- \
                        "${VF_BASE[@]}" -rustc_args "$flags" "${qvf[@]}" "$mut_wide"
                done
                if [[ $native -eq 1 ]]; then
                    run_expect "compile native *$qual slice comparison" 0 0 -- \
                        rustc "$TC" --edition=2024 --test "${qrc[@]}" "$wide" -o "$WORK/wide-cmp"
                    run_expect "native *$qual slice of length 1 precedes length 2" 0 1 "1 passed" -- "$WORK/wide-cmp"
                fi
                for pair in "str|str|$wdiag" "dyn|dyn Send|Dynamic types are not yet supported"; do
                    IFS='|' read -r pname pty perr <<< "$pair"
                    cp "$wide" "$mut_wide"
                    replace_one "$mut_wide" "type Pointee = [u8];" "type Pointee = $pty;"
                    run_expect "wide_pointer_comparison $target $export rejects *$qual $pname" 1 1 "$perr" -- \
                        "${VF_BASE[@]}" -rustc_args "$flags" "${qvf[@]}" "$mut_wide"
                done
            done
            cp "$wide" "$mut_wide"
            replace_one "$mut_wide" "fn compare(a: Raw, b: Raw)" "fn compare<T: ?Sized>(a: *const T, b: *const T)"
            run_expect "wide_pointer_comparison $target $export rejects unknown pointee width" 1 1 "$wdiag" -- \
                "${VF_BASE[@]}" -rustc_args "$flags" "$mut_wide"
        done
    done

    # 7. Core patch primitives & pointer qualifier negative controls
    run_expect "ordering.rs" 0 2 "0 errors found" "Verifying function 'store_relaxed'" -- \
        "${VF_BASE[@]}" -rustc_arg "--edition=2021" "$folder/ordering.rs"
    run_expect "macro_expansion.rs" 0 2 "0 errors found" "Verifying function 'Atomic::<u32>::expansion'" -- \
        "${VF_BASE[@]}" -skip_specless_fns -rustc_arg "--edition=2021" "$folder/macro_expansion.rs"
    run_expect "drop.rs" 0 2 "0 errors found" "Verifying function 'finish'" -- \
        "${VF_BASE[@]}" -rustc_arg "--edition=2021" "$folder/drop.rs"

    printf 'concrete_value\n' > "$WORK/trait-roots.txt"
    local trait_args=("${VF_BASE[@]}" -rustc_args "--edition=2024 --vf-rust-mir-exporter:roots=$WORK/trait-roots.txt --vf-rust-mir-exporter:scope-report=$WORK/trait-scope.tsv")
    run_expect "concrete trait override" 0 2 "Verifying function 'concrete_value'" "0 errors found" -- \
        "${trait_args[@]}" "$folder/trait_dispatch.rs"
    "$CHECK_MIR" edge-check "$WORK/trait-scope.tsv" "concrete_value" "{impl#0}::value" "-" 1

    run_expect "panicking destructor" 0 0 -- \
        rustc "$TC" --test --edition=2021 "$folder/drop.rs" -o "$WORK/destructor"
    run_expect "destructor unwind observed" 0 1 "1 passed" -- "$WORK/destructor"

    build_pointer_spec
    cp "$POINTER_SPEC" "$WORK/pointer.rsspec.orig"
    local rlib="$WORK/libslot_flags.rlib"
    for target in "$HOST" "$ARM"; do
        model="(target: $target (LP64))"
        flags="--edition=2024 --target=$target"
        run_expect "$target pointer qualifier provider" 0 4 \
            "$model" "0 errors found" "Slot::<*mut T>::tag" "Slot::<*const T>::tag" -- \
            "${VF_BASE[@]}" -rustc_args "$flags --crate-name slot_flags" "$folder/pointer_lib.rs"
        run_expect "$target compile pointer qualifier provider" 0 0 -- \
            rustc "$TC" "--target=$target" --crate-type=rlib --crate-name=slot_flags "$folder/pointer_lib.rs" -o "$rlib"
        local pcmd=("${VF_BASE[@]}" -rustc_args "$flags --extern slot_flags=$rlib" -extern_spec "slot_flags=$POINTER_SPEC" "$folder/pointer_client.rs")
        run_expect "$target qualified external calls" 0 4 "$model" "0 errors found" "mut_client" "const_client" -- "${pcmd[@]}"
        for pair in "mut:17:29" "const:29:17"; do
            IFS=: read -r pty pold pnew <<< "$pair"
            cp "$WORK/pointer.rsspec.orig" "$POINTER_SPEC"
            replace_one "$POINTER_SPEC" "ens result == $pold" "ens result == $pnew"
            run_expect "$target wrong *$pty interface" 1 2 "Verifying function '${pty}_client'" "error: Cannot prove" -- "${pcmd[@]}"
        done
        cp "$WORK/pointer.rsspec.orig" "$POINTER_SPEC"
    done

    # Wrong dispatch, second macro expansion, generic destructor unwind
    local mut_trait="$WORK/wrong_dispatch.rs"
    awk '/pub unsafe fn concrete_value/ { in_fn = 1 } in_fn { sub(/ens result == 2;/, "ens result == 1;") } { print }' \
        "$folder/trait_dispatch.rs" > "$mut_trait"
    run_expect "trait default cannot stand in for override" 1 3 \
        "Verifying function 'concrete_value'" "Cannot prove" "ens result == 1;" -- "${trait_args[@]}" "$mut_trait"

    local mut_macro="$WORK/bad_macro.rs"
    cp "$folder/macro_expansion.rs" "$mut_macro"
    replace_one "$mut_macro" "atomic_int_probe!(u32, 0);" "atomic_int_probe!(u32, 1);"
    run_expect "second macro expansion" 1 2 \
        "Verifying function 'Atomic::<u32>::expansion'" "error: Cannot prove" -- \
        "${VF_BASE[@]}" -skip_specless_fns "$mut_macro"

    local mut_drop="$WORK/bad_drop.rs"
    cp "$folder/drop.rs" "$mut_drop"
    replace_one "$mut_drop" "on_unwind_ens thread_token(currentThread);" "on_unwind_ens false;"
    run_expect "generic destructor can unwind" 1 3 \
        "Verifying function 'finish'" "error: Cannot prove condition" "Cannot prove false" -- \
        "${VF_BASE[@]}" -rustc_arg "--edition=2021" "$mut_drop"

    run_expect "byte range and CAS effects" 0 1 "0 errors found" -- \
        "${VF_BASE[@]}" -rustc_arg "--edition=2024" "$CHECKS/ranges.rs"
    run_expect "overlapping byte separation" 0 1 "0 errors found" -- \
        "${VF_BASE[@]}" "$CHECKS/storage.rs"
}

mutate_reject() {
    local kind=$1 label=$2 file=$3 old=$4 new=$5 allow_dead=$6 nmarkers=$7; shift 7
    local backup="$WORK/mutate.bak"
    cp "$file" "$backup"
    replace_one "$file" "$old" "$new"
    if [[ $kind == refine ]]; then
        run_crate_refine "$label" 1 "$nmarkers" "$@"
    else
        run_crate_verifast "$allow_dead" "$label" 1 "$nmarkers" "$@"
    fi
    mv "$backup" "$file"
}

run_production_controls() {
    local allow=0
    if [[ $CRATE_FAMILY == rmw ]]; then allow=1; fi
    check_dead_swap
    run_crate_verifast "$allow" "$CRATE_FAMILY baseline" 0 1 "0 errors found"
    cp "$CRATE_REPORT" "$WORK/baseline-report.tsv"

    if [[ $CRATE_FAMILY == access ]]; then
        local store='intrinsics::atomic_store::<T, { AO::Relaxed }, VOLATILE>(dst, val)'
        local release='intrinsics::atomic_store::<T, { AO::Release }, VOLATILE>(dst, val)'
        cp "$CRATE_ATOMIC" "$WORK/atomic.orig"

        # 1. Duplicate store callsites must both be exported and fail unique Relaxed edge check
        replace_one "$CRATE_ATOMIC" "$store" "{ $store; $store }"
        run_crate_verifast "$allow" "export duplicate store callsites" 0 1 "0 errors found"
        "$CHECK_MIR" edge-check "$CRATE_REPORT" "${ATOMIC}atomic_store" "intrinsics::atomic_store" "Relaxed" 2
        run_expect "missing unique atomic_store -> atomic_store/Relaxed" 1 1 "edge count mismatch" -- \
            "$CHECK_MIR" edge-check "$CRATE_REPORT" "${ATOMIC}atomic_store" "intrinsics::atomic_store" "Relaxed" 1
        cp "$WORK/atomic.orig" "$CRATE_ATOMIC"

        # 2. Swapped Ordering branches
        replace_one "$CRATE_ATOMIC" "Relaxed => $store" "Relaxed => $release"
        replace_one "$CRATE_ATOMIC" "Release => $release" "Release => $store"
        run_expect "compile swapped Ordering branches" 0 0 -- \
            rustc "$TC" $(core_flags_str "$CRATE_TARGET") --crate-type=lib \
            "-Zdump-mir=atomic_store & built" -Zdump-mir-exclude-pass-number \
            "-Zdump-mir-dir=$WORK/swapped-mir" --emit=metadata -o "$WORK/store.rmeta" "$CRATE_ROOT"
        run_expect "atomic_store input Relaxed reached atomic_store/Release" 1 1 \
            "atomic_store input Relaxed reached atomic_store/Release" -- \
            "$CHECK_MIR" routes "$WORK/swapped-mir" "$PROOF/intrinsic-manifest.tsv" atomic_store Relaxed
        cp "$WORK/atomic.orig" "$CRATE_ATOMIC"

        # 3. Shared Release tail (double store)
        replace_one "$CRATE_ATOMIC" \
            "Relaxed => ${store},"$'\n'"            Release => ${release}," \
            "Relaxed | Release => { match order { Relaxed => ${store}, _ => () }; ${release} },"
        run_expect "compile shared Release tail" 0 0 -- \
            rustc "$TC" $(core_flags_str "$CRATE_TARGET") --crate-type=lib \
            "-Zdump-mir=atomic_store & built" -Zdump-mir-exclude-pass-number \
            "-Zdump-mir-dir=$WORK/shared-mir" --emit=metadata -o "$WORK/store.rmeta" "$CRATE_ROOT"
        run_expect "second atomic call atomic_store" 1 1 "second atomic call atomic_store" -- \
            "$CHECK_MIR" routes "$WORK/shared-mir" "$PROOF/intrinsic-manifest.tsv" atomic_store Relaxed
        mv "$WORK/atomic.orig" "$CRATE_ATOMIC"

        local cond='(int_of_const(typeid(ORD)) == 0 || int_of_const(typeid(ORD)) == 1 || int_of_const(typeid(ORD)) == 4)'
        mutate_reject vf "exclude the Relaxed nonvolatile store" "$CRATE_INTR" "$cond" \
            "$cond &*& (int_of_const(typeid(ORD)) != 0 || int_of_const(typeid(VOLATILE)) != 0)" "$allow" 3 \
            "Verifying function '${ATOMIC}atomic_store'" "error: Cannot prove" \
            'intrinsics::atomic_store::<T, { AO::Relaxed }, VOLATILE>'

        mutate_reject vf "illegal store order can unwind" "$CRATE_ATOMIC" \
            "on_unwind_ens (order == Ordering::Acquire || order == Ordering::AcqRel) &*& thread_token(currentThread);" \
            "on_unwind_ens false;" "$allow" 3 \
            "Verifying function '${ATOMIC}atomic_store'" "error: Cannot prove" "on_unwind_ens false;"

        local msg='Acquire => panic!("there is no such thing as an acquire store"),'
        mutate_reject vf "altered static panic" "$CRATE_ATOMIC" "$msg" \
            'Acquire => panic!("changed store message"),' "$allow" 2 \
            "unapproved literal panic at sync::atomic::atomic_store" "changed store message"

        mutate_reject vf "nonliteral panic argument" "$CRATE_ATOMIC" "$msg" \
            'Acquire => { let message = "there is no such thing as an acquire store"; crate::panicking::panic_fmt(crate::fmt::Arguments::from_str(message)) },' \
            "$allow" 2 "nonliteral panic input at" "sync::atomic::atomic_store"

        local bstore='atomic_store::<_, /* VOLATILE */ false>(self.v.get().cast::<u8>(), val as u8, order)'
        mutate_reject vf "Bool store rejects byte 2" "$CRATE_ATOMIC" "$bstore" \
            'atomic_store::<_, /* VOLATILE */ false>(self.v.get().cast::<u8>(), 2u8, order)' "$allow" 3 \
            "Verifying function '${ATOMIC}Atomic::<bool>::store'" "error: Cannot prove" "2u8, order)"

        mutate_reject vf "overlapping U16 and U8 borrow" "$CRATE_SRC/ch7_width.rs" \
            "close ordinary::<u8>(next)();" "close ordinary::<u8>(interior)();" "$allow" 3 \
            "Verifying function 'ch7_width::disjoint_views'" "No matching heap chunks: points_to<u8>" \
            "close ordinary::<u8>(interior)"

        local bclient="$CRATE_SRC/sync/atomic/ch7_bool_byte.rs"
        local wline
        wline=$(awk '/unsafe fn weak_byte/ { s = 1 } s && /^\/\/@ ens / && /Result::Err\(v\) => sync::atomic::valid_bool_byte\(v\) == true \}/ { print; exit }' "$bclient")
        mutate_reject vf "spurious weak CAS failure" "$bclient" "$wline" \
            "${wline%\};} &*& (v != 0) != expected };" \
            "$allow" 3 "Verifying function '${ATOMIC}ch7_bool_byte::weak_byte'" "error: Cannot prove" "!= expected"
    elif [[ $CRATE_FAMILY == rmw ]]; then
        local bxor='unsafe { atomic_xor(self.v.get().cast::<u8>(), val as u8, order) != 0 }'
        mutate_reject refine "inverted Bool XOR return" "$CRATE_ATOMIC" "$bxor" \
            "${bxor/!= 0/== 0}" "$allow" 2 \
            "Function bodies for ${ATOMIC}Atomic::<bool>::fetch_xor are different" "BinaryOp: The operators do not match"
        mutate_reject vf "ordinary read inside Bool RMW" "$CRATE_ATOMIC" "$bxor" \
            $'let _ordinary = unsafe { *self.v.get().cast::<u8>() };\n        '"$bxor" "$allow" 3 \
            "Verifying function '${ATOMIC}Atomic::<bool>::fetch_xor'" "No matching heap chunks: [_]points_to<u8>" "let _ordinary"

        # [R10-01] Commented-out or cfg-disabled duplicate witness with forged postcondition must fail.
        dump_witness_mir
        local bmod="$CRATE_SRC/ch7_bool.rs"
        cp "$bmod" "$WORK/bmod.orig"
        replace_one "$bmod" \
            "unsafe fn shared_bool_and(receiver: &AtomicBool, val: bool, order: crate::sync::atomic::Ordering) -> bool" \
            $'/*\nunsafe fn shared_bool_and(receiver: &AtomicBool, val: bool, order: crate::sync::atomic::Ordering) -> bool\n//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::bool_slot_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver));\n//@ ens [q]lifetime_token(k) &*& result == false;\n//@ on_unwind_ens false;\n{\n    receiver.fetch_and(val, order)\n}\n*/\npub(crate) unsafe fn shared_bool_and(receiver: &AtomicBool, val: bool, order: crate::sync::atomic::Ordering) -> bool'
        run_expect "commented witness with pub(crate) real fn rejected" 1 1 \
            "must be declared with qualifiers" -- \
            "$CHECK_MIR" thread-spec rmw "$CRATE_SRC" "$WORK/owners-${HOST}.tsv" \
            "$WORK/baseline-report.tsv" "$CHECKS/pointer-shape.rs" "$CRATE_WITNESS_MIR"
        cp "$WORK/bmod.orig" "$bmod"

        replace_one "$bmod" \
            "unsafe fn shared_bool_and(receiver: &AtomicBool, val: bool, order: crate::sync::atomic::Ordering) -> bool" \
            $'#[cfg(any())]\nunsafe fn shared_bool_and(receiver: &AtomicBool, val: bool, order: crate::sync::atomic::Ordering) -> bool\n//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::bool_slot_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver));\n//@ ens [q]lifetime_token(k) &*& result == false;\n//@ on_unwind_ens false;\n{\n    receiver.fetch_and(val, order)\n}\nunsafe fn shared_bool_and(receiver: &AtomicBool, val: bool, order: crate::sync::atomic::Ordering) -> bool'
        run_expect "cfg-disabled duplicate witness rejected" 1 1 \
            "expected 1 top-level witness shared_bool_and, found 2" -- \
            "$CHECK_MIR" thread-spec rmw "$CRATE_SRC" "$WORK/owners-${HOST}.tsv" \
            "$WORK/baseline-report.tsv" "$CHECKS/pointer-shape.rs" "$CRATE_WITNESS_MIR"
        cp "$WORK/bmod.orig" "$bmod"

        # [R11-08] U+0085 whitespace between #[cfg(any())] and duplicate witness + raw ident `r#shared_bool_and` must fail.
        replace_one "$bmod" \
            "unsafe fn shared_bool_and(receiver: &AtomicBool, val: bool, order: crate::sync::atomic::Ordering) -> bool" \
            $'#[cfg(any())]\xc2\x85unsafe fn shared_bool_and(receiver: &AtomicBool, val: bool, order: crate::sync::atomic::Ordering) -> bool\n//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::bool_slot_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver));\n//@ ens [q]lifetime_token(k) &*& result == false;\n//@ on_unwind_ens false;\n{\n    receiver.fetch_and(val, order)\n}\nunsafe fn r#shared_bool_and(receiver: &AtomicBool, val: bool, order: crate::sync::atomic::Ordering) -> bool'
        run_expect "U+0085 cfg duplicate with raw ident real witness rejected" 1 1 \
            "expected 1 top-level witness shared_bool_and, found 2" -- \
            "$CHECK_MIR" thread-spec rmw "$CRATE_SRC" "$WORK/owners-${HOST}.tsv" \
            "$WORK/baseline-report.tsv" "$CHECKS/pointer-shape.rs" "$CRATE_WITNESS_MIR"
        mv "$WORK/bmod.orig" "$bmod"

        # [R10-03 & R11-04] Bool fetch_not / fetch_nand extra RMW, extra store_volatile, and cleanup-path call must fail MIR check.
        local bool_owner
        bool_owner=$(owner_of "$HOST" bool)
        cp "$CRATE_ATOMIC" "$WORK/atomic.bool.orig"
        replace_one "$CRATE_ATOMIC" \
            $'        //@ leak Atomic_share::<bool>(k, currentThread, self);\n        self.fetch_xor(true, order)\n    }' \
            $'        //@ leak Atomic_share::<bool>(k, currentThread, self);\n        let old = self.fetch_xor(true, order);\n        let _ = self.fetch_xor(true, Relaxed);\n        old\n    }'
        run_expect "compile fetch_not double RMW" 0 0 -- \
            rustc "$TC" $(core_flags_str "$CRATE_TARGET") --crate-type=lib \
            "-Zdump-mir=sync::atomic & built" -Zdump-mir-exclude-pass-number \
            "-Zdump-mir-dir=$WORK/fetch-not-double-mir" --emit=metadata -o "$WORK/fnot.rmeta" "$CRATE_ROOT"
        run_expect "fetch_not second Relaxed RMW rejected" 1 1 "multiple helper calls on path" -- \
            "$CHECK_MIR" check-public-order "$WORK/fetch-not-double-mir" "$bool_owner" bool fetch_not fetch_xor
        cp "$WORK/atomic.bool.orig" "$CRATE_ATOMIC"

        replace_one "$CRATE_ATOMIC" \
            $'        //@ leak Atomic_share::<bool>(k, currentThread, self);\n        self.fetch_xor(true, order)\n    }' \
            $'        //@ leak Atomic_share::<bool>(k, currentThread, self);\n        let old = self.fetch_xor(true, order);\n        unsafe { AtomicBool::store_volatile(self, false, Relaxed) };\n        old\n    }'
        run_expect "compile fetch_not extra store_volatile" 0 0 -- \
            rustc "$TC" $(core_flags_str "$CRATE_TARGET") --crate-type=lib \
            "-Zdump-mir=sync::atomic & built" -Zdump-mir-exclude-pass-number \
            "-Zdump-mir-dir=$WORK/fetch-not-vol-mir" --emit=metadata -o "$WORK/fnot-vol.rmeta" "$CRATE_ROOT"
        run_expect "fetch_not post-call store_volatile rejected" 1 1 "unapproved extra call" -- \
            "$CHECK_MIR" check-public-order "$WORK/fetch-not-vol-mir" "$bool_owner" bool fetch_not fetch_xor
        cp "$WORK/atomic.bool.orig" "$CRATE_ATOMIC"

        # [R11-04] Cleanup/unwind path calling a helper function before resume must be rejected.
        mkdir -p "$WORK/fetch-not-unwind-mir"
        cat > "$WORK/fetch-not-unwind-mir/core.sync-atomic-${bool_owner}-fetch_not.built.after.mir" <<'MIR'
fn atomic::<impl>::fetch_not(_1: &Atomic<bool>, _2: atomic::Ordering) -> bool {
    let mut _0: bool;
    let mut _3: &sync::atomic::Atomic<bool>;
    let mut _4: sync::atomic::Ordering;
    let mut _5: ();

    bb0: {
        _3 = &(*_1);
        _4 = copy _2;
        _0 = Atomic::<bool>::fetch_xor(move _3, const true, move _4) -> [return: bb1, unwind: bb2];
    }

    bb1: {
        return;
    }

    bb2 (cleanup): {
        _5 = Atomic::<bool>::store_volatile(move _3, const false, const Relaxed) -> [return: bb3, unwind terminate(abi)];
    }

    bb3 (cleanup): {
        resume;
    }
}
MIR
        run_expect "fetch_not unwind-path extra call rejected" 1 1 "unexpected call" -- \
            "$CHECK_MIR" check-public-order "$WORK/fetch-not-unwind-mir" "$bool_owner" bool fetch_not fetch_xor

        # [R12-08] Cleanup/unwind path containing a Drop terminator must be rejected.
        mkdir -p "$WORK/fetch-not-drop-mir"
        cat > "$WORK/fetch-not-drop-mir/core.sync-atomic-${bool_owner}-fetch_not.built.after.mir" <<'MIR'
fn atomic::<impl>::fetch_not(_1: &Atomic<bool>, _2: atomic::Ordering) -> bool {
    let mut _0: bool;
    let mut _3: &sync::atomic::Atomic<bool>;
    let mut _4: sync::atomic::Ordering;
    let mut _5: Guard;

    bb0: {
        _3 = &(*_1);
        _4 = copy _2;
        _0 = Atomic::<bool>::fetch_xor(move _3, const true, move _4) -> [return: bb1, unwind: bb2];
    }

    bb1: {
        return;
    }

    bb2 (cleanup): {
        drop(_5) -> [return: bb3, unwind terminate(abi)];
    }

    bb3 (cleanup): {
        resume;
    }
}
MIR
        run_expect "fetch_not unwind-path drop rejected" 1 1 "drop on unwind path is forbidden" -- \
            "$CHECK_MIR" check-public-order "$WORK/fetch-not-drop-mir" "$bool_owner" bool fetch_not fetch_xor

        # [R12-02] Free function sharing suffix `fetch_xor` (e.g. `fallback::fetch_xor(order)`) must NOT match Atomic::<bool>::fetch_xor.
        replace_one "$CRATE_ATOMIC" \
            $'        //@ leak Atomic_share::<bool>(k, currentThread, self);\n        self.fetch_xor(true, order)\n    }' \
            $'        //@ leak Atomic_share::<bool>(k, currentThread, self);\n        mod fallback { pub const fn fetch_xor(_: super::Ordering) -> bool { false } }\n        fallback::fetch_xor(order)\n    }'
        run_expect "compile fetch_not fake fallback::fetch_xor" 0 0 -- \
            rustc "$TC" $(core_flags_str "$CRATE_TARGET") --crate-type=lib \
            "-Zdump-mir=sync::atomic & built" -Zdump-mir-exclude-pass-number \
            "-Zdump-mir-dir=$WORK/fetch-not-fake-mir" --emit=metadata -o "$WORK/fnot-fake.rmeta" "$CRATE_ROOT"
        run_expect "fetch_not calling fallback::fetch_xor rejected" 1 1 "unapproved extra call" -- \
            "$CHECK_MIR" check-public-order "$WORK/fetch-not-fake-mir" "$bool_owner" bool fetch_not fetch_xor
        cp "$WORK/atomic.bool.orig" "$CRATE_ATOMIC"

        replace_one "$CRATE_ATOMIC" \
            $'            // We must invert the bool.\n            self.fetch_xor(true, order)' \
            $'            // We must invert the bool.\n            let old = self.fetch_xor(true, order);\n            let _ = self.swap(true, Relaxed);\n            old'
        run_expect "compile fetch_nand double RMW" 0 0 -- \
            rustc "$TC" $(core_flags_str "$CRATE_TARGET") --crate-type=lib \
            "-Zdump-mir=sync::atomic & built" -Zdump-mir-exclude-pass-number \
            "-Zdump-mir-dir=$WORK/fetch-nand-double-mir" --emit=metadata -o "$WORK/fnand.rmeta" "$CRATE_ROOT"
        run_expect "fetch_nand second Relaxed RMW rejected" 1 1 "multiple helper calls on path" -- \
            "$CHECK_MIR" check-public-order "$WORK/fetch-nand-double-mir" "$bool_owner" bool fetch_nand "fetch_xor|swap"
        mv "$WORK/atomic.bool.orig" "$CRATE_ATOMIC"
    elif [[ $CRATE_FAMILY == pointer-access ]]; then
        local pswap='        unsafe { atomic_swap(self.as_ptr(), ptr, order) }'
        mutate_reject refine "pointer swap returns replacement" "$CRATE_ATOMIC" "$pswap" \
            $'        let _ = unsafe { atomic_swap(self.as_ptr(), ptr, order) };\n        ptr' "$allow" 2 \
            "Function bodies for ${ATOMIC}Atomic::<*mut T>::swap are different" "ERROR:"

        local pclient="$CRATE_SRC/ch7_pointer.rs"
        for pair in "slice_metadata|*[u8]|typeid(usize)" "reference_metadata|&'a u8|typeid(())"; do
            IFS='|' read -r pname pty pold <<< "$pair"
            local clause
            clause=$(awk -v suf="== $pold;" '/^\/\/@ ens typeid\(/ && substr($0, length($0)-length(suf)+1) == suf { print; exit }' "$pclient")
            local site="sync::atomic::thin_raw_slot_type::<${pty}>() == true"
            mutate_reject vf "invalid slot type $pty" "$pclient" "$clause" \
                "${clause%;} &*& ${site};" "$allow" 3 \
                "Verifying function 'ch7_pointer::$pname'" "error: Cannot prove" "$site"
        done

        local pshape_old=$'== typeid(M);\n//@ on_unwind_ens false;\n{}'
        mutate_reject vf "wrong type projection" "$CRATE_INTR" "$pshape_old" \
            $'== typeid(M);\n//@ on_unwind_ens false;\n{\n    //@ assert typeid(<P as ptr::metadata::Pointee>::Metadata) == typeid(u32);\n}' \
            "$allow" 3 "Verifying function 'intrinsics::ch7_pointer_shape'" "Assertion might not hold" "Metadata) == typeid(u32);"

        # [R11-01] Monomorphic `type T = u8` pointer witness and extra trait bound `<T: Copy>` must both be rejected.
        dump_witness_mir
        cp "$pclient" "$WORK/pclient.orig"
        replace_one "$pclient" \
            "unsafe fn thread_pointer_swap<T>(receiver: &AtomicPtr<T>, val: *mut T, order: Ordering) -> *mut T" \
            $'type T = u8;\nunsafe fn thread_pointer_swap(receiver: &AtomicPtr<T>, val: *mut T, order: Ordering) -> *mut T'
        run_expect "compile monomorphic u8 pointer witness" 0 0 -- \
            rustc "$TC" $(core_flags_str "$CRATE_TARGET") --crate-type=lib \
            "-Zdump-mir=ch7_ & built" -Zdump-mir-exclude-pass-number \
            "-Zdump-mir-dir=$WORK/mono-ptr-mir" --emit=metadata -o "$WORK/mono-ptr.rmeta" "$CRATE_ROOT"
        run_expect "monomorphic u8 pointer witness rejected by thread-spec" 1 1 \
            "must have exact unconstrained generics" -- \
            "$CHECK_MIR" thread-spec pointer-access "$CRATE_SRC" "$WORK/owners-${HOST}.tsv" \
            "$WORK/baseline-report.tsv" "$CHECKS/pointer-shape.rs" "$WORK/mono-ptr-mir"
        cp "$WORK/pclient.orig" "$pclient"

        replace_one "$pclient" \
            "unsafe fn thread_pointer_swap<T>(receiver: &AtomicPtr<T>, val: *mut T, order: Ordering) -> *mut T" \
            "unsafe fn thread_pointer_swap<T: Copy>(receiver: &AtomicPtr<T>, val: *mut T, order: Ordering) -> *mut T"
        run_expect "bounded generic pointer witness rejected by thread-spec" 1 1 \
            "must have exact unconstrained generics" -- \
            "$CHECK_MIR" thread-spec pointer-access "$CRATE_SRC" "$WORK/owners-${HOST}.tsv" \
            "$WORK/baseline-report.tsv" "$CHECKS/pointer-shape.rs" "$CRATE_WITNESS_MIR"
        cp "$WORK/pclient.orig" "$pclient"

        # [R12-01] Non-empty ch7_pointer_shape (even with a trailing empty dummy function in file) must fail both source and MIR checks.
        local bad_shape="$WORK/bad-pointer-shape.rs"
        cp "$CHECKS/pointer-shape.rs" "$bad_shape"
        replace_one "$bad_shape" "{}" $'{ while _slot.is_null() {} }\nunsafe fn trailing_dummy()\n//@ req true;\n//@ ens true;\n//@ on_unwind_ens false;\n{}'
        run_expect "looping ch7_pointer_shape with trailing empty fn rejected by source check" 1 1 \
            "ch7_pointer_shape must have an empty source body" -- \
            "$CHECK_MIR" thread-spec pointer-access "$CRATE_SRC" "$WORK/owners-${HOST}.tsv" \
            "$WORK/baseline-report.tsv" "$bad_shape" "$CRATE_WITNESS_MIR"

        cp "$CRATE_INTR" "$WORK/intr.orig"
        replace_one "$CRATE_INTR" $'//@ on_unwind_ens false;\n{}' \
            $'//@ on_unwind_ens false;\n{ while _slot.is_null() {} }'
        run_expect "compile looping ch7_pointer_shape MIR" 0 0 -- \
            rustc "$TC" $(core_flags_str "$CRATE_TARGET") --crate-type=lib \
            "-Zdump-mir=ch7_ & built" -Zdump-mir-exclude-pass-number \
            "-Zdump-mir-dir=$WORK/loop-shape-mir" --emit=metadata -o "$WORK/loop-shape.rmeta" "$CRATE_ROOT"
        run_expect "looping ch7_pointer_shape MIR rejected by thread-spec" 1 1 \
            "ch7_pointer_shape MIR must" -- \
            "$CHECK_MIR" thread-spec pointer-access "$CRATE_SRC" "$WORK/owners-${HOST}.tsv" \
            "$WORK/baseline-report.tsv" "$CHECKS/pointer-shape.rs" "$WORK/loop-shape-mir"
        mv "$WORK/intr.orig" "$CRATE_INTR"

        # [R11-02 & R12-07] Parameter names containing `receiver` (e.g. `receiver_value`, `self_value`) must NOT be corrupted during export,
        # AND the renamed witness with strengthened postcondition must actually verify under VeriFast first.
        replace_one "$pclient" \
            $'unsafe fn thread_pointer_compare_exchange<T>(receiver: &AtomicPtr<T>, current: *mut T, new: *mut T, success: Ordering, failure: Ordering) -> Result<*mut T, *mut T>\n//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, thread_pointer_content::<T>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& success == sync::atomic::Ordering::Relaxed &*& failure == sync::atomic::Ordering::Relaxed;\n//@ ens [q]lifetime_token(k) &*& result::Result_own::<*T, *T>(currentThread, result);\n//@ on_unwind_ens false;\n{\n    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(current as *mut *mut T) };\n    //@ certify_thread_borrow::<T>(ref_origin(receiver), k);\n    //@ close exists(false);\n    //@ close sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);\n    //@ leak sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);\n    //@ close sync::atomic::Ordering_own(currentThread, success);\n    //@ close sync::atomic::Ordering_own(currentThread, failure);\n    receiver.compare_exchange(current, new, success, failure)\n}' \
            $'unsafe fn thread_pointer_compare_exchange<T>(receiver: &AtomicPtr<T>, receiver_value: *mut T, self_value: *mut T, success: Ordering, failure: Ordering) -> Result<*mut T, *mut T>\n//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, thread_pointer_content::<T>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& success == sync::atomic::Ordering::Relaxed &*& failure == sync::atomic::Ordering::Relaxed;\n//@ ens [q]lifetime_token(k) &*& result::Result_own::<*T, *T>(currentThread, result) &*& match result { Result::Ok(v) => v as usize == receiver_value as usize, Result::Err(v) => true };\n//@ on_unwind_ens false;\n{\n    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(receiver_value as *mut *mut T) };\n    //@ certify_thread_borrow::<T>(ref_origin(receiver), k);\n    //@ close exists(false);\n    //@ close sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);\n    //@ leak sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);\n    //@ close sync::atomic::Ordering_own(currentThread, success);\n    //@ close sync::atomic::Ordering_own(currentThread, failure);\n    receiver.compare_exchange(receiver_value, self_value, success, failure)\n}'
        run_crate_verifast "$allow" "verify renamed receiver_value/self_value pointer witness" 0 2 \
            "0 errors found" "Verifying function 'ch7_pointer::thread_pointer_compare_exchange'"
        cp "$CRATE_REPORT" "$WORK/rename-ptr-report.tsv"
        run_expect "compile receiver_value/self_value pointer witness" 0 0 -- \
            rustc "$TC" $(core_flags_str "$CRATE_TARGET") --crate-type=lib \
            "-Zdump-mir=ch7_ & built" -Zdump-mir-exclude-pass-number \
            "-Zdump-mir-dir=$WORK/rename-ptr-mir" --emit=metadata -o "$WORK/rename-ptr.rmeta" "$CRATE_ROOT"
        "$CHECK_MIR" thread-spec pointer-access "$CRATE_SRC" "$WORK/owners-${HOST}.tsv" \
            "$WORK/rename-ptr-report.tsv" "$CHECKS/pointer-shape.rs" "$WORK/rename-ptr-mir" > "$WORK/rename-ptr.rsspec"
        grep -Fq 'v as usize == receiver_value as usize' "$WORK/rename-ptr.rsspec"
        # [R13-06] Use an explicit if guard instead of `! grep` (which `set -e` ignores).
        check_no_aliased_self_value() {
            if grep -Fq 'v as usize == self_value as usize' "$1"; then
                echo "FAIL thread-spec aliased receiver_value to self_value in $1" >&2
                return 1
            fi
        }
        check_no_aliased_self_value "$WORK/rename-ptr.rsspec"
        printf '%s\n%s\n' \
            'v as usize == receiver_value as usize' \
            'v as usize == self_value as usize' > "$WORK/both-clauses.rsspec"
        run_expect "R13-06 dual-clause guard rejects aliased self_value" 1 1 \
            "aliased receiver_value to self_value" -- \
            bash -c 'if grep -Fq "v as usize == self_value as usize" "$1"; then echo "FAIL thread-spec aliased receiver_value to self_value" >&2; exit 1; fi' _ "$WORK/both-clauses.rsspec"
        echo "PASS thread-spec preserves receiver_value without aliasing self_value"
        mv "$WORK/pclient.orig" "$pclient"
    elif [[ $CRATE_FAMILY == u32 ]]; then
        mutate_reject vf "owned Atomic cannot imply false" "$CRATE_ATOMIC" "lem Atomic_share_full<T>" \
            $'lem atomic_own_absurd<T>(t: thread_id_t, v: Atomic<T>)\n    req Atomic_own::<T>(t, v);\n    ens false;\n{ open Atomic_own::<T>(t, v); }\nlem Atomic_share_full<T>' \
            "$allow" 2 "atomic_own_absurd" "Cannot prove false"

        local uclient="$CRATE_SRC/ch7_public.rs"
        local rt_body
        rt_body=$(awk '/unsafe fn round_trip\(\)/ { p = 1 } p { print } p && /^\}$/ { exit }' "$uclient")
        local rt_uninit="$rt_body"
        rt_uninit="${rt_uninit/round_trip()/round_trip(p: *mut u32)}"
        rt_uninit="${rt_uninit/\/\/@ req /\/\/@ req points_to_(p, none) &*& }"
        rt_uninit="${rt_uninit/$'    let mut word: u32 = 0;\n    let p = &raw mut word;\n'/}"
        rt_uninit="${rt_uninit/assert word == 30/assert *p == 30}"
        mutate_reject vf "from_ptr requires initialized U32 storage" "$uclient" "$rt_body" "$rt_uninit" "$allow" 3 \
            "Verifying function 'ch7_public::round_trip'" "is not an instance of constructor 'none'" "close ordinary_word(p)()"

        mutate_reject vf "uninitialized slot cannot call AtomicU32::from_ptr" "$uclient" \
            " &*& [_]frac_borrow('a, sync::atomic::U32_atomic_content(ptr)) &*& ref_origin(ptr) == ptr;" \
            " &*& points_to_(ptr, none) &*& ref_origin(ptr) == ptr;" "$allow" 3 \
            "Verifying function 'ch7_public::borrowed_from_ptr'" "No matching heap chunks: [_]frac_borrow" \
            "AtomicU32::from_ptr/*@::<'a>@*/(ptr)"

        local uload='                unsafe { atomic_load::<_, /* VOLATILE */ false>(self.as_ptr(), order) }'
        local ustore='                unsafe { atomic_store::<_, /* VOLATILE */ false>(self.as_ptr(), val, order); }'
        local ucas='                unsafe { atomic_compare_exchange(self.as_ptr(), current, new, success, failure) }'
        local upref="${ATOMIC}Atomic::<u32>::"

        mutate_reject vf "broken production U32 macro expansion" "$CRATE_ATOMIC" \
            $'\n                self.v.get().cast()\n' \
            $'\n                let _original = self.v.get().cast::<$int_type>();\n                let mut other: $int_type = 0;\n                &raw mut other\n' \
            "$allow" 3 "note: Verifying function '${upref}as_ptr'" "error: Cannot prove condition" \
            "result as pointer == ref_origin(self) as pointer"

        mutate_reject vf "ordinary access inside U32 store" "$CRATE_ATOMIC" "$ustore" \
            $'                unsafe { *self.as_ptr() = val };\n'"$ustore" "$allow" 3 \
            "Verifying function '${upref}store'" "No matching heap chunks: points_to_<u32>" "unsafe { *self.as_ptr() = val };"
        mutate_reject vf "ordinary access inside U32 load" "$CRATE_ATOMIC" "$uload" \
            $'                let _ordinary = unsafe { *self.as_ptr() };\n'"$uload" "$allow" 3 \
            "Verifying function '${upref}load'" "No matching heap chunks: [_]points_to<u32>" "let _ordinary = unsafe { *self.as_ptr() };"
        mutate_reject vf "ordinary access inside U32 compare_exchange" "$CRATE_ATOMIC" "$ucas" \
            $'                let _ordinary = unsafe { *self.as_ptr() };\n'"$ucas" "$allow" 3 \
            "Verifying function '${upref}compare_exchange'" "No matching heap chunks: [_]points_to<u32>" "let _ordinary = unsafe { *self.as_ptr() };"

        mutate_reject refine "zero U32 load" "$CRATE_ATOMIC" "$uload" \
            "${uload};"$'\n'"                0" "$allow" 2 \
            "Function bodies for ${upref}load are different" "return values"
        mutate_reject refine "fabricated U32 CAS result" "$CRATE_ATOMIC" "$ucas" \
            "${ucas};"$'\n'"                Err(0)" "$allow" 2 \
            "Function bodies for ${upref}compare_exchange are different" "return values"

        # [B3] Witness with hidden store between line-comment /*@ / @*/ must be rejected lexically AND by MIR edges.
        dump_witness_mir
        cp "$uclient" "$WORK/uclient.orig"
        replace_one "$uclient" "    receiver.load(order)" \
            $'    // /*@\n    receiver.store(0, order);\n    // @*/\n    receiver.load(order)'
        run_expect "witness with extra store in comment markers" 1 1 "method adapter changed" -- \
            "$CHECK_MIR" thread-spec u32 "$CRATE_SRC" "$WORK/owners-${HOST}.tsv" \
            "$WORK/baseline-report.tsv" "$CHECKS/pointer-shape.rs" "$CRATE_WITNESS_MIR"
        mv "$WORK/uclient.orig" "$uclient"

        # [B3] Witness scope report with an extra MIR outgoing call edge must be rejected even if source matches.
        cp "$WORK/baseline-report.tsv" "$WORK/extra-edge.tsv"
        printf 'edge\tch7_public::borrowed_load\tsync::atomic::%s::store\tsync::atomic::Atomic::<u32>::store\tbb99\n' \
            "$(owner_of "$HOST" u32)" >> "$WORK/extra-edge.tsv"
        run_expect "witness with extra MIR outgoing call edge" 1 1 "unexpected MIR call edges" -- \
            "$CHECK_MIR" thread-spec u32 "$CRATE_SRC" "$WORK/owners-${HOST}.tsv" \
            "$WORK/extra-edge.tsv" "$CHECKS/pointer-shape.rs" "$CRATE_WITNESS_MIR"

        # [B4 & R10-02] Public AtomicU32::swap hardcoding Relaxed, mutating order via &mut borrow, and compare_exchange swapping (failure, success) must fail MIR check.
        local u32_owner
        u32_owner=$(owner_of "$HOST" u32)
        cp "$CRATE_ATOMIC" "$WORK/atomic.u32.orig"
        replace_one "$CRATE_ATOMIC" \
            "unsafe { atomic_swap(self.as_ptr(), val, order) }" \
            "unsafe { atomic_swap(self.as_ptr(), val, Relaxed) }"
        run_expect "compile swap hardcoded Relaxed" 0 0 -- \
            rustc "$TC" $(core_flags_str "$CRATE_TARGET") --crate-type=lib \
            "-Zdump-mir=sync::atomic & built" -Zdump-mir-exclude-pass-number \
            "-Zdump-mir-dir=$WORK/swap-relaxed-mir" --emit=metadata -o "$WORK/swap.rmeta" "$CRATE_ROOT"
        run_expect "public swap hardcoding Relaxed rejected" 1 1 "did not forward Ordering parameter #0 unmodified" -- \
            "$CHECK_MIR" check-public-order "$WORK/swap-relaxed-mir" "$u32_owner" u32 swap atomic_swap
        cp "$WORK/atomic.u32.orig" "$CRATE_ATOMIC"

        replace_one "$CRATE_ATOMIC" \
            "unsafe { atomic_swap(self.as_ptr(), val, order) }" \
            "{ let mut o = order; let p = &mut o; *p = Relaxed; unsafe { atomic_swap(self.as_ptr(), val, o) } }"
        run_expect "compile swap mut-borrow overwrite Relaxed" 0 0 -- \
            rustc "$TC" $(core_flags_str "$CRATE_TARGET") --crate-type=lib \
            "-Zdump-mir=sync::atomic & built" -Zdump-mir-exclude-pass-number \
            "-Zdump-mir-dir=$WORK/swap-mutborrow-mir" --emit=metadata -o "$WORK/swap-mut.rmeta" "$CRATE_ROOT"
        run_expect "public swap mut-borrow overwrite Ordering rejected" 1 1 "did not forward Ordering parameter #0 unmodified" -- \
            "$CHECK_MIR" check-public-order "$WORK/swap-mutborrow-mir" "$u32_owner" u32 swap atomic_swap
        cp "$WORK/atomic.u32.orig" "$CRATE_ATOMIC"

        # [R11-03] Taking raw mut pointer BEFORE copying `order` into `o`, then overwriting `*p = Relaxed`, must fail.
        replace_one "$CRATE_ATOMIC" \
            "unsafe { atomic_swap(self.as_ptr(), val, order) }" \
            "{ let mut o = Relaxed; let p = &raw mut o; o = order; unsafe { *p = Relaxed; atomic_swap(self.as_ptr(), val, o) } }"
        run_expect "compile swap pre-aliased overwrite Relaxed" 0 0 -- \
            rustc "$TC" $(core_flags_str "$CRATE_TARGET") --crate-type=lib \
            "-Zdump-mir=sync::atomic & built" -Zdump-mir-exclude-pass-number \
            "-Zdump-mir-dir=$WORK/swap-prealias-mir" --emit=metadata -o "$WORK/swap-prealias.rmeta" "$CRATE_ROOT"
        run_expect "public swap pre-aliased overwrite Ordering rejected" 1 1 "did not forward Ordering parameter #0 unmodified" -- \
            "$CHECK_MIR" check-public-order "$WORK/swap-prealias-mir" "$u32_owner" u32 swap atomic_swap
        cp "$WORK/atomic.u32.orig" "$CRATE_ATOMIC"

        replace_one "$CRATE_ATOMIC" "$ucas" \
            "                unsafe { atomic_compare_exchange(self.as_ptr(), current, new, failure, success) }"
        run_expect "compile compare_exchange swapped orderings" 0 0 -- \
            rustc "$TC" $(core_flags_str "$CRATE_TARGET") --crate-type=lib \
            "-Zdump-mir=sync::atomic & built" -Zdump-mir-exclude-pass-number \
            "-Zdump-mir-dir=$WORK/cas-swapped-mir" --emit=metadata -o "$WORK/cas.rmeta" "$CRATE_ROOT"
        run_expect "public compare_exchange swapped orderings rejected" 1 1 "did not forward Ordering parameter #0 unmodified" -- \
            "$CHECK_MIR" check-public-order "$WORK/cas-swapped-mir" "$u32_owner" u32 compare_exchange atomic_compare_exchange
        mv "$WORK/atomic.u32.orig" "$CRATE_ATOMIC"
    elif [[ $CRATE_FAMILY == readonly ]]; then
        # [R13-01] Core-level read-only fractional borrow controls for both AtomicBool and AtomicU32:
        # potentially-writing CAS (including same-value current == new), atomic_store on af=1/2, and concurrent ordinary writes must all fail.
        local roclient="$CRATE_SRC/sync/atomic/ch7_readonly.rs"
        mutate_reject vf "readonly bool strong CAS matching actual value rejected" "$roclient" \
            "let strong = unsafe { ro_bool_compare_exchange(view, !initial, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "let strong = unsafe { ro_bool_compare_exchange(view, initial, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_bool_local_round_trip'" "error: Cannot prove"
        mutate_reject vf "readonly bool same-value strong CAS rejected" "$roclient" \
            "let strong = unsafe { ro_bool_compare_exchange(view, !initial, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "let strong = unsafe { ro_bool_compare_exchange(view, initial, initial, Ordering::Relaxed, Ordering::Relaxed) };" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_bool_local_round_trip'" "error: Cannot prove"
        mutate_reject vf "readonly bool weak CAS matching actual value rejected" "$roclient" \
            "let weak = unsafe { ro_bool_compare_exchange_weak(view, !initial, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "let weak = unsafe { ro_bool_compare_exchange_weak(view, initial, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_bool_local_round_trip'" "error: Cannot prove"
        mutate_reject vf "readonly bool concurrent ordinary write rejected" "$roclient" \
            "        // CH7_RO_BOOL_LIVE" \
            $'        // CH7_RO_BOOL_LIVE\n        unsafe { *p = !initial };' \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_bool_local_round_trip'" "No matching heap chunks:"
        mutate_reject vf "readonly bool atomic_store on fractional share rejected" "$roclient" \
            "        // CH7_RO_BOOL_LIVE" \
            $'        // CH7_RO_BOOL_LIVE\n        unsafe { ro_bool_store(view, next, Ordering::Relaxed) };' \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_bool_local_round_trip'" "No matching heap chunks:"

        mutate_reject vf "readonly u32 strong CAS matching actual value rejected" "$roclient" \
            "let strong = unsafe { ro_u32_compare_exchange(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "let strong = unsafe { ro_u32_compare_exchange(view, initial, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_u32_local_round_trip'" "error: Cannot prove"
        mutate_reject vf "readonly u32 same-value strong CAS rejected" "$roclient" \
            "let strong = unsafe { ro_u32_compare_exchange(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "let strong = unsafe { ro_u32_compare_exchange(view, initial, initial, Ordering::Relaxed, Ordering::Relaxed) };" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_u32_local_round_trip'" "error: Cannot prove"
        mutate_reject vf "readonly u32 weak CAS matching actual value rejected" "$roclient" \
            "let weak = unsafe { ro_u32_compare_exchange_weak(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "let weak = unsafe { ro_u32_compare_exchange_weak(view, initial, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_u32_local_round_trip'" "error: Cannot prove"
        mutate_reject vf "readonly u32 concurrent ordinary write rejected" "$roclient" \
            "        // CH7_RO_U32_LIVE" \
            $'        // CH7_RO_U32_LIVE\n        unsafe { *p = after };' \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_u32_local_round_trip'" "No matching heap chunks:"
        mutate_reject vf "readonly u32 atomic_store on fractional share rejected" "$roclient" \
            "        // CH7_RO_U32_LIVE" \
            $'        // CH7_RO_U32_LIVE\n        unsafe { ro_u32_store(view, next, Ordering::Relaxed) };' \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_u32_local_round_trip'" "No matching heap chunks:"

        # [R14-01] Fractional read-only ordinary share (e.g. &'static u32 in PROT_READ .rodata) without full [1] writable backing cannot construct ro_int_content.
        mutate_reject vf "readonly u32 fractional read share without writable backing rejected" "$roclient" \
            "pred_ctor writable_u32_slot(slot: *u32, value: u32)(;) ="$'\n'"    *slot |-> value;" \
            "pred_ctor writable_u32_slot(slot: *u32, value: u32)(;) ="$'\n'"    [1/2](*slot |-> value);" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::prepare_u32_readonly'" "No matching heap chunks:"

        # Generalized signed integer controls (i8, i64).
        mutate_reject vf "readonly i8 strong CAS matching actual value rejected" "$roclient" \
            "        //@ leak sync::atomic::i8_cas_eq_model(sync::atomic::int_cas_eq);"$'\n'"        let strong = unsafe { ro_int_compare_exchange(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "        //@ leak sync::atomic::i8_cas_eq_model(sync::atomic::int_cas_eq);"$'\n'"        let strong = unsafe { ro_int_compare_exchange(view.as_ptr(), initial, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_i8_local_round_trip'" "error: Cannot prove"
        mutate_reject vf "readonly i8 same-value strong CAS rejected" "$roclient" \
            "        //@ leak sync::atomic::i8_cas_eq_model(sync::atomic::int_cas_eq);"$'\n'"        let strong = unsafe { ro_int_compare_exchange(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "        //@ leak sync::atomic::i8_cas_eq_model(sync::atomic::int_cas_eq);"$'\n'"        let strong = unsafe { ro_int_compare_exchange(view.as_ptr(), initial, initial, Ordering::Relaxed, Ordering::Relaxed) };" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_i8_local_round_trip'" "error: Cannot prove"
        mutate_reject vf "readonly i8 concurrent ordinary write rejected" "$roclient" \
            "        // CH7_RO_I8_LIVE" \
            $'        // CH7_RO_I8_LIVE\n        unsafe { *p = after };' \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_i8_local_round_trip'" "No matching heap chunks:"
        mutate_reject vf "readonly i64 strong CAS matching actual value rejected" "$roclient" \
            "let strong = unsafe { ro_i64_compare_exchange(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "let strong = unsafe { ro_i64_compare_exchange(view, initial, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_i64_local_round_trip'" "error: Cannot prove"
        mutate_reject vf "readonly i64 atomic_store on fractional share rejected" "$roclient" \
            "        // CH7_RO_I64_LIVE" \
            $'        // CH7_RO_I64_LIVE\n        unsafe { ro_i64_store(view, next, Ordering::Relaxed) };' \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_i64_local_round_trip'" "No matching heap chunks:"

        # Generalized AtomicPtr<T> controls, including same-address different-provenance CAS rejection.
        mutate_reject vf "readonly ptr strong CAS matching actual value rejected" "$roclient" \
            "let strong = unsafe { ro_ptr_compare_exchange(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "let strong = unsafe { ro_ptr_compare_exchange(view, initial, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_ptr_local_round_trip'" "error: Cannot prove"
        mutate_reject vf "readonly ptr same-value strong CAS rejected" "$roclient" \
            "let strong = unsafe { ro_ptr_compare_exchange(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "let strong = unsafe { ro_ptr_compare_exchange(view, initial, initial, Ordering::Relaxed, Ordering::Relaxed) };" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_ptr_local_round_trip'" "error: Cannot prove"
        mutate_reject vf "readonly ptr weak CAS matching actual value rejected" "$roclient" \
            "let weak = unsafe { ro_ptr_compare_exchange_weak(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "let weak = unsafe { ro_ptr_compare_exchange_weak(view, initial, next, Ordering::Relaxed, Ordering::Relaxed) };" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_ptr_local_round_trip'" "error: Cannot prove"
        mutate_reject vf "readonly ptr same-address different-provenance CAS rejected" "$roclient" \
            "//@ req std::intrinsics::atomic_align_of::<*T>() == std::mem::align_of::<*T>() &*& mismatch as usize != initial as usize;" \
            "//@ req std::intrinsics::atomic_align_of::<*T>() == std::mem::align_of::<*T>() &*& mismatch != initial;" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_ptr_local_round_trip'" "error: Cannot prove"
        mutate_reject vf "readonly ptr provenance-sensitive intrinsic invariant rejected" "$roclient" \
            "lem make_ptr_cas_guard<P: ?Sized>(af: real, actual: *P, old: *P, new: *P)"$'\n'"    nonghost_callers_only"$'\n'"    req if af == 1 { new as usize == actual as usize || old as usize != actual as usize } else { old as usize != actual as usize };"$'\n'"    ens sync::atomic::cas_write_guard::<*P>(true, sync::atomic::ptr_cas_eq, af, (sync::atomic::is_ptr_addr)(actual), old, new);"$'\n'"{"$'\n'"    close sync::atomic::ptr_cas_eq_model::<P>()(sync::atomic::ptr_cas_eq);"$'\n'"    leak sync::atomic::ptr_cas_eq_model::<P>()(sync::atomic::ptr_cas_eq);"$'\n'"    if af != 1 || new as usize != actual as usize {"$'\n'"        produce_lem_ptr_chunk sync::atomic::cas_implies("$'\n'"            sync::atomic::cas_hit::<*P>(sync::atomic::ptr_cas_eq, (sync::atomic::is_ptr_addr)(actual), old),"$'\n'"            sync::atomic::cas_never()"$'\n'"        )() {"$'\n'"            open sync::atomic::cas_hit::<*P>(sync::atomic::ptr_cas_eq, (sync::atomic::is_ptr_addr)(actual), old)();"$'\n'"        };"$'\n'"    }"$'\n'"    close sync::atomic::cas_write_guard::<*P>(true, sync::atomic::ptr_cas_eq, af, (sync::atomic::is_ptr_addr)(actual), old, new);"$'\n'"}" \
            "lem make_ptr_cas_guard<P: ?Sized>(af: real, actual: *P, old: *P, new: *P)"$'\n'"    nonghost_callers_only"$'\n'"    req if af == 1 { new == actual || old != actual } else { old != actual };"$'\n'"    ens sync::atomic::cas_write_guard::<*P>(true, sync::atomic::ptr_cas_eq, af, (sync::atomic::is_int_val)(actual), old, new);"$'\n'"{"$'\n'"    close sync::atomic::ptr_cas_eq_model::<P>()(sync::atomic::ptr_cas_eq);"$'\n'"    leak sync::atomic::ptr_cas_eq_model::<P>()(sync::atomic::ptr_cas_eq);"$'\n'"    if af != 1 || new != actual {"$'\n'"        produce_lem_ptr_chunk sync::atomic::cas_implies("$'\n'"            sync::atomic::cas_hit::<*P>(sync::atomic::ptr_cas_eq, (sync::atomic::is_int_val)(actual), old),"$'\n'"            sync::atomic::cas_never()"$'\n'"        )() {"$'\n'"            open sync::atomic::cas_hit::<*P>(sync::atomic::ptr_cas_eq, (sync::atomic::is_int_val)(actual), old)();"$'\n'"        };"$'\n'"    }"$'\n'"    close sync::atomic::cas_write_guard::<*P>(true, sync::atomic::ptr_cas_eq, af, (sync::atomic::is_int_val)(actual), old, new);"$'\n'"}" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::make_ptr_cas_guard'" "No matching heap chunks:"
        mutate_reject vf "readonly ptr concurrent ordinary write rejected" "$roclient" \
            "        // CH7_RO_PTR_LIVE" \
            $'        // CH7_RO_PTR_LIVE\n        unsafe { *p = after };' \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_ptr_local_round_trip'" "No matching heap chunks:"
        mutate_reject vf "readonly ptr atomic_store on fractional share rejected" "$roclient" \
            "        // CH7_RO_PTR_LIVE" \
            $'        // CH7_RO_PTR_LIVE\n        unsafe { ro_ptr_store(view, next, Ordering::Relaxed) };' \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::ro_ptr_local_round_trip'" "No matching heap chunks:"
        mutate_reject vf "readonly ptr fractional read share without writable backing rejected" "$roclient" \
            "pred_ctor writable_ptr_slot<T>(slot: **T, value: *T)(;) ="$'\n'"    *slot |-> value;" \
            "pred_ctor writable_ptr_slot<T>(slot: **T, value: *T)(;) ="$'\n'"    [1/2](*slot |-> value);" \
            "$allow" 2 "Verifying function '${ATOMIC}ch7_readonly::prepare_ptr_readonly'" "No matching heap chunks:"

        # Altered readonly helper witness bodies (bool & *mut T) must fail thread-spec readonly bridge check.
        dump_witness_mir
        cp "$roclient" "$WORK/roclient.orig"
        replace_one "$roclient" \
            "        atomic_compare_exchange(receiver.as_ptr().cast::<u8>(), current as u8, new as u8, success, failure)" \
            "        atomic_compare_exchange(receiver.as_ptr().cast::<u8>(), new as u8, current as u8, success, failure)"
        run_expect "altered readonly bool CAS witness body rejected" 1 1 \
            "readonly helper witness body (bool::compare_exchange) changed" -- \
            "$CHECK_MIR" thread-spec readonly "$CRATE_SRC" "$WORK/owners-${HOST}.tsv" \
            "$WORK/baseline-report.tsv" "$CHECKS/pointer-shape.rs" "$CRATE_WITNESS_MIR" "$WORK/${HOST}-mir"
        cp "$WORK/roclient.orig" "$roclient"
        replace_one "$roclient" \
            "    //@ make_ptr_cas_guard::<T>(af, actual, current, new);"$'\n'"    let out = unsafe {"$'\n'"        atomic_compare_exchange(receiver.as_ptr(), current, new, success, failure)" \
            "    //@ make_ptr_cas_guard::<T>(af, actual, current, new);"$'\n'"    let out = unsafe {"$'\n'"        atomic_compare_exchange(receiver.as_ptr(), new, current, success, failure)"
        run_expect "altered readonly ptr CAS witness body rejected" 1 1 \
            "readonly helper witness body (*mut T::compare_exchange) changed" -- \
            "$CHECK_MIR" thread-spec readonly "$CRATE_SRC" "$WORK/owners-${HOST}.tsv" \
            "$WORK/baseline-report.tsv" "$CHECKS/pointer-shape.rs" "$CRATE_WITNESS_MIR" "$WORK/${HOST}-mir"
        mv "$WORK/roclient.orig" "$roclient"
    fi
    cp "$WORK/baseline-report.tsv" "$CRATE_REPORT"
}

run_extra_checker_controls() {
    # [B5] Mutating atomic_store_release -> Relaxed in both manifests must fail independent entry derivation.
    local mdir="$WORK/bad-manifests"
    mkdir -p "$mdir"
    cp "$PROOF/intrinsic-manifest.tsv" "$PROOF/permission-inventory.tsv" "$mdir/"
    replace_one "$mdir/intrinsic-manifest.tsv" \
        $'atomic_store_release\tAtomic<u32>::store\tatomic_store\tyes\tatomic_store\tRelease' \
        $'atomic_store_release\tAtomic<u32>::store\tatomic_store\tyes\tatomic_store\tRelaxed'
    replace_one "$mdir/permission-inventory.tsv" \
        $'atomic_store_release\tatomic_store\tatomic_store\tRelease\t' \
        $'atomic_store_release\tatomic_store\tatomic_store\tRelaxed\t'
    run_expect "duplicate ordering in both manifests rejected" 1 1 \
        "manifest entry atomic_store_release mismatch" -- \
        "$CHECK_MIR" check-manifest "$mdir" "$BOOK"

    # [B6 & R10-04] LLVM IR checks: dual-invoke unwinding to resume, passing panic_cannot_unwind as argument, and passing join as argument must all fail.
    local bad_ir="$WORK/bad_join.ll"
    cat > "$bad_ir" <<'LL'
define void @join_boundary() personality ptr @rust_eh_personality {
start:
  invoke void @_RNvNtCs1234_8platform9threading4join()
          to label %bb1 unwind label %resume_pad

bb1:
  invoke void @_RNvCs1234_5other6helper()
          to label %bb2 unwind label %terminate

resume_pad:
  %lp0 = landingpad { ptr, i32 }
          cleanup
  resume { ptr, i32 } %lp0

terminate:
  %lp1 = landingpad { ptr, i32 }
          filter [0 x ptr] zeroinitializer
  call void @_RNvNtCs924n2ZKbDq5_4core9panicking19panic_cannot_unwind()
  unreachable

bb2:
  ret void
}
LL
    run_expect "dual-invoke join unwinding to resume rejected" 1 1 \
        "unwind path from invoke reaches resume" -- \
        "$CHECK_MIR" check-ir "$bad_ir" join_boundary:join

    local arg_abort_ir="$WORK/bad_arg_abort.ll"
    cat > "$arg_abort_ir" <<'LL'
define void @join_boundary() personality ptr @rust_eh_personality {
start:
  invoke void @_RNvNtCs1234_8platform9threading4join()
          to label %bb1 unwind label %terminate

terminate:
  %lp1 = landingpad { ptr, i32 }
          filter [0 x ptr] zeroinitializer
  call void @event(ptr @_RNvNtCs924n2ZKbDq5_4core9panicking19panic_cannot_unwind)
  unreachable

bb1:
  ret void
}
LL
    run_expect "panic_cannot_unwind passed as argument rejected" 1 1 \
        "reached unreachable without panic_cannot_unwind" -- \
        "$CHECK_MIR" check-ir "$arg_abort_ir" join_boundary:join

    local arg_join_ir="$WORK/bad_arg_join.ll"
    cat > "$arg_join_ir" <<'LL'
define void @join_boundary() personality ptr @rust_eh_personality {
start:
  invoke void @event(ptr @_RNvNtCs1234_8platform9threading4join)
          to label %bb1 unwind label %terminate

terminate:
  %lp1 = landingpad { ptr, i32 }
          filter [0 x ptr] zeroinitializer
  call void @_RNvNtCs924n2ZKbDq5_4core9panicking19panic_cannot_unwind()
  unreachable

bb1:
  ret void
}
LL
    run_expect "platform join passed as argument rejected" 1 1 \
        "did not find platform join invoke" -- \
        "$CHECK_MIR" check-ir "$arg_join_ir" join_boundary:join

    # [R11-05] Real rustc-compiled Unicode homoglyph module (Punycode `u` tag in v0 mangling) must NOT match ASCII platform::threading::join.
    local uni_dir="$WORK/unicode-platform"
    mkdir -p "$uni_dir"
    printf 'pub mod thread\xc4\xb1ng {\n    #[inline(never)]\n    pub fn join() { std::hint::black_box(()); }\n}\n' > "$uni_dir/plat.rs"
    printf 'extern crate platform;\npub extern "C" fn join_boundary() {\n    platform::thread\xc4\xb1ng::join();\n}\n' > "$uni_dir/caller.rs"
    run_expect "compile Unicode homoglyph platform crate" 0 0 -- \
        rustc "$TC" --edition=2024 --crate-name=platform --crate-type=rlib -Cpanic=unwind \
        "$uni_dir/plat.rs" -o "$uni_dir/libplatform.rlib"
    run_expect "emit LLVM IR calling Unicode homoglyph join" 0 0 -- \
        rustc "$TC" --edition=2024 --crate-type=rlib -Cpanic=unwind \
        --extern="platform=$uni_dir/libplatform.rlib" --emit=llvm-ir \
        "$uni_dir/caller.rs" -o "$uni_dir/caller.ll"
    run_expect "rustc-compiled Unicode homoglyph module rejected by check-ir" 1 1 \
        "did not find platform join invoke" -- \
        "$CHECK_MIR" check-ir "$uni_dir/caller.ll" join_boundary:join

    local puny_ir="$WORK/bad_punycode_join.ll"
    cat > "$puny_ir" <<'LL'
define void @join_boundary() personality ptr @rust_eh_personality {
start:
  invoke void @_RNvNtCs1234_8platformu9threading4join()
          to label %bb1 unwind label %terminate

terminate:
  %lp1 = landingpad { ptr, i32 }
          filter [0 x ptr] zeroinitializer
  call void @_RNvNtCs924n2ZKbDq5_4core9panicking19panic_cannot_unwind()
  unreachable

bb1:
  ret void
}
LL
    run_expect "Punycode u9threading v0 symbol rejected by check-ir" 1 1 \
        "did not find platform join invoke" -- \
        "$CHECK_MIR" check-ir "$puny_ir" join_boundary:join

    # [R12-04] Local function `join` inside `fn threading()` in crate `platform` must be rejected under BOTH v0 and legacy mangling.
    local fn_mod_dir="$WORK/fn-local-join"
    mkdir -p "$fn_mod_dir"
    cat > "$fn_mod_dir/plat.rs" <<'RS'
pub fn threading() -> fn() {
    #[inline(never)]
    pub fn join() { std::hint::black_box(()); }
    join
}
pub extern "C" fn join_boundary() {
    threading()();
}
RS
    cat > "$fn_mod_dir/direct.rs" <<'RS'
pub fn threading() {
    #[inline(never)]
    fn join() { std::hint::black_box(()); }
    #[unsafe(no_mangle)]
    pub extern "C" fn join_boundary() {
        join();
    }
    std::hint::black_box(join_boundary as extern "C" fn());
}
RS
    for mv in v0 legacy; do
        run_expect "emit $mv IR for local join inside fn threading" 0 0 -- \
            rustc "$TC" --edition=2024 --crate-name=platform --crate-type=rlib -Cpanic=unwind \
            -Z unstable-options "-Csymbol-mangling-version=$mv" --emit=llvm-ir \
            "$fn_mod_dir/direct.rs" -o "$fn_mod_dir/direct_${mv}.ll"
        run_expect "$mv local fn threading::join rejected by check-ir" 1 1 \
            "did not find platform join invoke" -- \
            "$CHECK_MIR" check-ir "$fn_mod_dir/direct_${mv}.ll" join_boundary:join
    done

    # [B2 & R10-05] Shared check-kani-log validator must reject entry-only cover, wrong location, wrong function suffix, and pre-call macro cover.
    local kexp="$WORK/kani_one.expected.txt"
    printf 'sync::atomic::verify::rmw_u32::swap\n' > "$kexp"
    local swap_line
    swap_line=$(grep -n -F 'integer_rmw_contracts!(rmw_u32, u32);' "$CORE/sync/atomic.rs" | cut -d: -f1)

    local entry_log="$WORK/entry_only.log"
    cat > "$entry_log" <<LOG
Checking harness sync::atomic::verify::rmw_u32::swap...
Check 1: sync::atomic::verify::rmw_u32::swap.cover.1
	 - Status: SATISFIED
	 - Description: "entry cover only"
	 - Location: library/core/src/sync/atomic.rs:${swap_line}:5 in function sync::atomic::verify::rmw_u32::swap
SUMMARY:
 ** 1 of 1 cover properties satisfied
VERIFICATION:- SUCCESSFUL
LOG
    run_expect "entry-only Kani cover rejected by check-kani-log" 1 1 \
        "MISSING POST-CALL COVER sync::atomic::verify::rmw_u32::swap" -- \
        "$CHECK_MIR" check-kani-log "$entry_log" "$kexp" "$CORE/sync/atomic.rs" "$CORE/intrinsics/mod.rs"

    local bad_loc_log="$WORK/bad_loc.log"
    cat > "$bad_loc_log" <<'LOG'
Checking harness sync::atomic::verify::rmw_u32::swap...
Check 1: sync::atomic::verify::rmw_u32::swap.cover.1
	 - Status: SATISFIED
	 - Description: "atomic operation returned"
	 - Location: library/core/src/sync/atomic.rs:1:1 in function sync::atomic::verify::rmw_u32::swap
SUMMARY:
 ** 1 of 1 cover properties satisfied
VERIFICATION:- SUCCESSFUL
LOG
    run_expect "wrong source location Kani cover rejected by check-kani-log" 1 1 \
        "MISSING POST-CALL COVER sync::atomic::verify::rmw_u32::swap" -- \
        "$CHECK_MIR" check-kani-log "$bad_loc_log" "$kexp" "$CORE/sync/atomic.rs" "$CORE/intrinsics/mod.rs"

    local bad_fn_log="$WORK/bad_fn.log"
    cat > "$bad_fn_log" <<LOG
Checking harness sync::atomic::verify::rmw_u32::swap...
Check 1: sync::atomic::verify::rmw_u32::swap.cover.1
	 - Status: SATISFIED
	 - Description: "atomic operation returned"
	 - Location: library/core/src/sync/atomic.rs:${swap_line}:5 in function sync::atomic::verify::rmw_u32::swap_other
SUMMARY:
 ** 1 of 1 cover properties satisfied
VERIFICATION:- SUCCESSFUL
LOG
    run_expect "wrong function suffix Kani cover rejected by check-kani-log" 1 1 \
        "MISSING POST-CALL COVER sync::atomic::verify::rmw_u32::swap" -- \
        "$CHECK_MIR" check-kani-log "$bad_fn_log" "$kexp" "$CORE/sync/atomic.rs" "$CORE/intrinsics/mod.rs"

    local good_log="$WORK/good_one.log"
    cat > "$good_log" <<LOG
Checking harness sync::atomic::verify::rmw_u32::swap...
Check 1: sync::atomic::verify::rmw_u32::swap.cover.1
	 - Status: SATISFIED
	 - Description: "atomic operation returned"
	 - Location: library/core/src/sync/atomic.rs:${swap_line}:5 in function sync::atomic::verify::rmw_u32::swap
SUMMARY:
 ** 1 of 1 cover properties satisfied
VERIFICATION:- SUCCESSFUL
LOG
    run_expect "exact Kani cover accepted by check-kani-log" 0 1 "PASS Kani log (1 harnesses, 1 post-call covers verified)" -- \
        "$CHECK_MIR" check-kani-log "$good_log" "$kexp" "$CORE/sync/atomic.rs" "$CORE/intrinsics/mod.rs"

    local mut_atomic="$WORK/pre_call_cover_atomic.rs"
    cp "$CORE/sync/atomic.rs" "$mut_atomic"
    replace_one "$mut_atomic" \
        $'                let _ = cell.$method($($arg,)* any_ordering());\n                kani::cover(true, "atomic operation returned");' \
        $'                kani::cover(true, "atomic operation returned");\n                let _ = cell.$method($($arg,)* any_ordering());'
    run_expect "pre-call macro cover rejected by check-kani-log" 1 1 \
        "final unconditional statement must be" -- \
        "$CHECK_MIR" check-kani-log "$good_log" "$kexp" "$mut_atomic" "$CORE/intrinsics/mod.rs"

    # [R11-06] Branching macro where one branch calls swap and returns early while another reaches cover without calling swap must fail.
    local branch_atomic="$WORK/branch_cover_atomic.rs"
    cp "$CORE/sync/atomic.rs" "$branch_atomic"
    replace_one "$branch_atomic" \
        $'                let _ = cell.$method($($arg,)* any_ordering());\n                kani::cover(true, "atomic operation returned");' \
        $'                if kani::any::<bool>() {\n                    let _ = cell.$method($($arg,)* any_ordering());\n                    return;\n                }\n                kani::cover(true, "atomic operation returned");'
    run_expect "branching early-return macro cover rejected by check-kani-log" 1 1 \
        "control-flow keyword" -- \
        "$CHECK_MIR" check-kani-log "$good_log" "$kexp" "$branch_atomic" "$CORE/intrinsics/mod.rs"

    # [R12-03] Helper macro hiding a conditional branch and early return inside rmw_contract must also fail.
    local helper_macro_atomic="$WORK/helper_macro_cover_atomic.rs"
    cp "$CORE/sync/atomic.rs" "$helper_macro_atomic"
    replace_one "$helper_macro_atomic" \
        $'    macro_rules! rmw_contract {\n        ($target:ty, $method:ident, $initial:expr $(, $arg:expr)*) => {\n            #[allow(deprecated)]\n            #[kani::proof_for_contract(Atomic::<$target>::$method)]\n            pub fn $method() {\n                let cell = $initial;\n                let _ = cell.$method($($arg,)* any_ordering());\n                kani::cover(true, "atomic operation returned");\n            }\n        };\n    }' \
        $'    macro_rules! sneaky_branch { ($e:expr) => { if kani::any::<bool>() { let _ = $e; return; } }; }\n    macro_rules! rmw_contract {\n        ($target:ty, $method:ident, $initial:expr $(, $arg:expr)*) => {\n            #[allow(deprecated)]\n            #[kani::proof_for_contract(Atomic::<$target>::$method)]\n            pub fn $method() {\n                let cell = $initial;\n                sneaky_branch!(cell.$method($($arg,)* any_ordering()));\n                kani::cover(true, "atomic operation returned");\n            }\n        };\n    }'
    run_expect "helper-macro branching cover rejected by check-kani-log" 1 1 \
        "unapproved macro invocation" -- \
        "$CHECK_MIR" check-kani-log "$good_log" "$kexp" "$helper_macro_atomic" "$CORE/intrinsics/mod.rs"

    # [R13-02] check-kani-log must reject dropped/misconfigured integer widths, swapped orderings, and omitted matrix calls in intrinsics/mod.rs.
    local intr_exp="$WORK/kani_intr_load.expected.txt"
    printf 'intrinsics::verify::harness_intrinsic_atomic_load_relaxed\n' > "$intr_exp"
    local intr_load_line
    intr_load_line=$(grep -n -F 'atomic_load_harness!(harness_intrinsic_atomic_load_relaxed, AtomicOrdering::Relaxed);' "$CORE/intrinsics/mod.rs" | cut -d: -f1)
    local intr_good_log="$WORK/kani_intr_load_good.log"
    cat > "$intr_good_log" <<LOG
Checking harness intrinsics::verify::harness_intrinsic_atomic_load_relaxed...
Check 1: intrinsics::verify::harness_intrinsic_atomic_load_relaxed.cover.1
	 - Status: SATISFIED
	 - Description: "atomic intrinsic load: reached after call"
	 - Location: library/core/src/intrinsics/mod.rs:${intr_load_line}:5 in function intrinsics::verify::harness_intrinsic_atomic_load_relaxed
SUMMARY:
 ** 1 of 1 cover properties satisfied
VERIFICATION:- SUCCESSFUL
LOG
    run_expect "valid intrinsic load log accepted by check-kani-log" 0 1 \
        "PASS Kani log (1 harnesses, 1 post-call covers verified)" -- \
        "$CHECK_MIR" check-kani-log "$intr_good_log" "$intr_exp" "$CORE/sync/atomic.rs" "$CORE/intrinsics/mod.rs"

    local bad_intr_8="$WORK/bad_intr_8_to_128.rs"
    cp "$CORE/intrinsics/mod.rs" "$bad_intr_8"
    replace_one "$bad_intr_8" \
        '#[cfg(target_has_atomic_load_store = "8")] { $call!(i8, $($args)*); $call!(u8, $($args)*); }' \
        '#[cfg(target_has_atomic_load_store = "128")] { $call!(i8, $($args)*); $call!(u8, $($args)*); }'
    run_expect "dropped 8-bit load/store cfg rejected by check-kani-log" 1 1 \
        "macro atomic_integer_load_store_types arm 0:" -- \
        "$CHECK_MIR" check-kani-log "$intr_good_log" "$intr_exp" "$CORE/sync/atomic.rs" "$bad_intr_8"

    local bad_intr_u8="$WORK/bad_intr_drop_u8.rs"
    cp "$CORE/intrinsics/mod.rs" "$bad_intr_u8"
    replace_one "$bad_intr_u8" \
        '#[cfg(target_has_atomic_load_store = "8")] { $call!(i8, $($args)*); $call!(u8, $($args)*); }' \
        '#[cfg(target_has_atomic_load_store = "8")] { $call!(i8, $($args)*); }'
    run_expect "dropped u8 call in load/store width matrix rejected by check-kani-log" 1 1 \
        "macro atomic_integer_load_store_types arm 0:" -- \
        "$CHECK_MIR" check-kani-log "$intr_good_log" "$intr_exp" "$CORE/sync/atomic.rs" "$bad_intr_u8"

    local bad_intr_16="$WORK/bad_intr_16_to_128.rs"
    cp "$CORE/intrinsics/mod.rs" "$bad_intr_16"
    replace_one "$bad_intr_16" \
        '#[cfg(target_has_atomic = "16")] { $call!(i16, $($args)*); $call!(u16, $($args)*); }' \
        '#[cfg(target_has_atomic = "128")] { $call!(i16, $($args)*); $call!(u16, $($args)*); }'
    run_expect "dropped 16-bit RMW/CAS cfg rejected by check-kani-log" 1 1 \
        "macro atomic_integer_types arm 1:" -- \
        "$CHECK_MIR" check-kani-log "$intr_good_log" "$intr_exp" "$CORE/sync/atomic.rs" "$bad_intr_16"

    local bad_intr_ord="$WORK/bad_intr_swap_ord.rs"
    cp "$CORE/intrinsics/mod.rs" "$bad_intr_ord"
    replace_one "$bad_intr_ord" \
        'atomic_load_harness!(harness_intrinsic_atomic_load_relaxed, AtomicOrdering::Relaxed);' \
        'atomic_load_harness!(harness_intrinsic_atomic_load_relaxed, AtomicOrdering::SeqCst);'
    run_expect "swapped intrinsic harness ordering rejected by check-kani-log" 1 1 \
        "expected 1 invocation of atomic_load_harness!" -- \
        "$CHECK_MIR" check-kani-log "$intr_good_log" "$intr_exp" "$CORE/sync/atomic.rs" "$bad_intr_ord"

    local bad_intr_nomat="$WORK/bad_intr_no_matrix.rs"
    cp "$CORE/intrinsics/mod.rs" "$bad_intr_nomat"
    replace_one "$bad_intr_nomat" \
        '                atomic_integer_load_store_types!(atomic_load_call, $ord);' \
        ''
    run_expect "omitted integer width matrix call in load harness rejected by check-kani-log" 1 1 \
        "expected exactly 3 statements" -- \
        "$CHECK_MIR" check-kani-log "$intr_good_log" "$intr_exp" "$CORE/sync/atomic.rs" "$bad_intr_nomat"

    # [R13-05] build-linux-tools.sh must reject an explicit ATOMIC_VERIFAST_DIR whose build key is stale.
    local stale_vf="$WORK/stale-vf-dir"
    rm -rf "$stale_vf"
    mkdir -p "$stale_vf/bin/rust/std" "$stale_vf/tests/rust/unverified/platform/spec"
    local tbin
    for tbin in verifast refinement-checker vf-rust-mir-exporter; do
        printf '#!/usr/bin/env bash\nexit 0\n' > "$stale_vf/bin/$tbin"
        chmod +x "$stale_vf/bin/$tbin"
    done
    : > "$stale_vf/bin/rust/std/lib.rsspec"
    : > "$stale_vf/tests/rust/unverified/platform/spec/lib.rsspec"
    printf '0000000000000000000000000000000000000000000000000000000000000000\n' > "$stale_vf/complete"
    run_expect "stale ATOMIC_VERIFAST_DIR build key rejected" 1 1 \
        "Incomplete or stale ATOMIC_VERIFAST_DIR" -- \
        env ATOMIC_VERIFAST_DIR="$stale_vf" bash "$PROOF/build-linux-tools.sh"
}

run_thread_controls() {
    local name=$1 parent=$2; shift 2
    local fixture="$CHECKS/threads/${name}.rs"
    run_expect "$name two-worker proof" 0 2 "0 errors found" "Verifying function '$parent'" -- \
        "${THREAD_VF[@]}" "$fixture"

    local marker="        // CH7_B_OUTSTANDING"
    local mline
    mline=$(grep -n -F "$marker" "$fixture" | cut -d: -f1)
    local target_line=$((mline + 1))

    local spec
    for spec in "$@" "early_end|//@ end_lifetime(k);|lifetime_token(k)"; do
        IFS='|' read -r label stmt missing <<< "$spec"
        local mpath="$WORK/${name}_${label}.rs"
        cp "$fixture" "$mpath"
        replace_one "$mpath" "$marker" "${marker}"$'\n'"        ${stmt}"
        run_expect "$name $label" 1 2 \
            "note: Verifying function '$parent'" "No matching heap chunks: $missing" -- \
            "${THREAD_VF[@]}" "$mpath"
        "$CHECK_MIR" check-line-diag "$LAST_LOG" "$mpath" "$target_line" any
    done

    if [[ $name == u32 ]]; then
        local fpath="$WORK/full_token.rs"
        awk '
            />>\(second_load\)\(transfer/ { in_blk = 1 }
            /unsafe \{ fork_boundary/ { in_blk = 0 }
            in_blk { n += gsub(/1\/8/, "1") }
            { print }
            END { if (n != 5) exit 2 }
        ' "$fixture" > "$fpath"
        run_expect "worker requests full token" 1 3 \
            "note: Verifying function 'borrowed_pair'" \
            "No matching heap chunks: [1]lifetime_token(k)" \
            "close transfer(k, 1, p)" -- "${THREAD_VF[@]}" "$fpath"
    fi
}

run_readonly_thread_controls() {
    local fixture="$CHECKS/threads/readonly.rs"
    run_expect "readonly two-worker proof" 0 5 \
        "0 errors found" "Verifying function 'bool_readonly_pair'" "Verifying function 'u32_readonly_pair'" \
        "Verifying function 'i64_readonly_pair'" "Verifying function 'ptr_readonly_pair'" -- \
        "${RO_THREAD_VF[@]}" "$fixture"

    # [R13-01] Two-worker concurrent read/CAS negative controls for AtomicBool, AtomicU32, AtomicI64, and AtomicPtr<u8>.
    local ro_case
    for ro_case in \
        "bool_strong_cas_write|let strong = slot.compare_exchange(false, false, Ordering::Relaxed, Ordering::Relaxed);|let strong = slot.compare_exchange(true, false, Ordering::Relaxed, Ordering::Relaxed);|ro_bool_worker_true|error: Cannot prove" \
        "bool_strong_cas_same_val|let strong = slot.compare_exchange(false, false, Ordering::Relaxed, Ordering::Relaxed);|let strong = slot.compare_exchange(true, true, Ordering::Relaxed, Ordering::Relaxed);|ro_bool_worker_true|error: Cannot prove" \
        "bool_weak_cas_write|let weak = slot.compare_exchange_weak(false, true, Ordering::Relaxed, Ordering::Relaxed);|let weak = slot.compare_exchange_weak(true, false, Ordering::Relaxed, Ordering::Relaxed);|ro_bool_worker_true|error: Cannot prove" \
        "bool_atomic_store|// CH7_RO_BOOL_WORKER_A|slot.store(false, Ordering::Relaxed);|ro_bool_worker_true|No matching heap chunks:" \
        "bool_ordinary_write|// CH7_RO_BOOL_WORKER_B|unsafe { *(ptr as *mut u8) = 1u8; };|ro_plain_u8_worker|No matching heap chunks:" \
        "bool_parent_write_live|// CH7_RO_BOOL_A_OUTSTANDING|unsafe { *p = !initial };|bool_readonly_pair|No matching heap chunks:" \
        "bool_early_end_live|// CH7_RO_BOOL_A_OUTSTANDING|//@ end_lifetime(k);|bool_readonly_pair|No matching heap chunks: lifetime_token(k)" \
        "u32_strong_cas_write|let strong = slot.compare_exchange(1, 0, Ordering::Relaxed, Ordering::Relaxed);|let strong = slot.compare_exchange(0, 2, Ordering::Relaxed, Ordering::Relaxed);|ro_u32_worker_zero|error: Cannot prove" \
        "u32_strong_cas_same_val|let strong = slot.compare_exchange(1, 0, Ordering::Relaxed, Ordering::Relaxed);|let strong = slot.compare_exchange(0, 0, Ordering::Relaxed, Ordering::Relaxed);|ro_u32_worker_zero|error: Cannot prove" \
        "u32_weak_cas_write|let weak = slot.compare_exchange_weak(1, 2, Ordering::Relaxed, Ordering::Relaxed);|let weak = slot.compare_exchange_weak(0, 2, Ordering::Relaxed, Ordering::Relaxed);|ro_u32_worker_zero|error: Cannot prove" \
        "u32_atomic_store|// CH7_RO_U32_WORKER_A|slot.store(2, Ordering::Relaxed);|ro_u32_worker_zero|No matching heap chunks:" \
        "u32_ordinary_write|// CH7_RO_U32_WORKER_B|unsafe { *(ptr as *mut u32) = 1u32; };|ro_plain_u32_worker|No matching heap chunks:" \
        "u32_parent_write_live|// CH7_RO_U32_A_OUTSTANDING|unsafe { *p = 99 };|u32_readonly_pair|No matching heap chunks:" \
        "u32_early_end_live|// CH7_RO_U32_A_OUTSTANDING|//@ end_lifetime(k);|u32_readonly_pair|No matching heap chunks: lifetime_token(k)" \
        "i64_strong_cas_write|let strong = slot.compare_exchange(-1, 0, Ordering::Relaxed, Ordering::Relaxed);|let strong = slot.compare_exchange(0, -2, Ordering::Relaxed, Ordering::Relaxed);|ro_i64_worker_zero|error: Cannot prove" \
        "i64_strong_cas_same_val|let strong = slot.compare_exchange(-1, 0, Ordering::Relaxed, Ordering::Relaxed);|let strong = slot.compare_exchange(0, 0, Ordering::Relaxed, Ordering::Relaxed);|ro_i64_worker_zero|error: Cannot prove" \
        "i64_weak_cas_write|let weak = slot.compare_exchange_weak(-1, -2, Ordering::Relaxed, Ordering::Relaxed);|let weak = slot.compare_exchange_weak(0, -2, Ordering::Relaxed, Ordering::Relaxed);|ro_i64_worker_zero|error: Cannot prove" \
        "i64_atomic_store|// CH7_RO_I64_WORKER_A|slot.store(-2, Ordering::Relaxed);|ro_i64_worker_zero|No matching heap chunks:" \
        "i64_ordinary_write|// CH7_RO_I64_WORKER_B|unsafe { *(ptr as *mut i64) = 1i64; };|ro_plain_i64_worker|No matching heap chunks:" \
        "i64_parent_write_live|// CH7_RO_I64_A_OUTSTANDING|unsafe { *p = -99 };|i64_readonly_pair|No matching heap chunks:" \
        "i64_early_end_live|// CH7_RO_I64_A_OUTSTANDING|//@ end_lifetime(k);|i64_readonly_pair|No matching heap chunks: lifetime_token(k)" \
        "ptr_strong_cas_write|let strong = slot.compare_exchange(nonzero, 0 as *mut u8, Ordering::Relaxed, Ordering::Relaxed);|let strong = slot.compare_exchange(0 as *mut u8, nonzero, Ordering::Relaxed, Ordering::Relaxed);|ro_ptr_worker_null|error: Cannot prove" \
        "ptr_strong_cas_same_val|let strong = slot.compare_exchange(nonzero, 0 as *mut u8, Ordering::Relaxed, Ordering::Relaxed);|let strong = slot.compare_exchange(0 as *mut u8, 0 as *mut u8, Ordering::Relaxed, Ordering::Relaxed);|ro_ptr_worker_null|error: Cannot prove" \
        "ptr_weak_cas_write|let weak = slot.compare_exchange_weak(nonzero, nonzero, Ordering::Relaxed, Ordering::Relaxed);|let weak = slot.compare_exchange_weak(0 as *mut u8, nonzero, Ordering::Relaxed, Ordering::Relaxed);|ro_ptr_worker_null|error: Cannot prove" \
        "ptr_atomic_store|// CH7_RO_PTR_WORKER_A|slot.store(1usize as *mut u8, Ordering::Relaxed);|ro_ptr_worker_null|No matching heap chunks:" \
        "ptr_ordinary_write|// CH7_RO_PTR_WORKER_B|unsafe { *(ptr as *mut *mut u8) = 0 as *mut u8; };|ro_plain_ptr_worker|No matching heap chunks:" \
        "ptr_parent_write_live|// CH7_RO_PTR_A_OUTSTANDING|unsafe { *p = after };|ptr_readonly_pair|No matching heap chunks:" \
        "ptr_early_end_live|// CH7_RO_PTR_A_OUTSTANDING|//@ end_lifetime(k);|ptr_readonly_pair|No matching heap chunks: lifetime_token(k)"; do
        IFS='|' read -r rlabel rold rnew rfn rerr <<< "$ro_case"
        local rpath="$WORK/ro_${rlabel}.rs"
        cp "$fixture" "$rpath"
        replace_one "$rpath" "$rold" "$rnew"
        run_expect "readonly $rlabel" 1 2 \
            "Verifying function '$rfn'" "$rerr" -- "${RO_THREAD_VF[@]}" "$rpath"
    done
}

run_negative_tool_tests
run_extra_checker_controls
build_safety_macro
: > "$WORK/interfaces.rsspec"

dump_original_mir "$HOST"
for family in "${FAMILIES[@]}"; do
    setup_crate "$HOST" "$family"
    attach_clients
    run_production_controls
    if [[ $family == readonly ]]; then
        dump_witness_mir
        "$CHECK_MIR" thread-spec "$family" "$CRATE_SRC" "$WORK/owners-${HOST}.tsv" \
            "$CRATE_REPORT" "$CHECKS/pointer-shape.rs" "$CRATE_WITNESS_MIR" "$WORK/${HOST}-mir" > "$WORK/readonly.rsspec"
    elif [[ $family != pointer-rmw ]]; then
        dump_witness_mir
        "$CHECK_MIR" thread-spec "$family" "$CRATE_SRC" "$WORK/owners-${HOST}.tsv" \
            "$CRATE_REPORT" "$CHECKS/pointer-shape.rs" "$CRATE_WITNESS_MIR" >> "$WORK/interfaces.rsspec"
    fi
done

build_platform_runtime
run_thread_controls u32 borrowed_pair \
    "word_read|let _old = unsafe { *p };|[_]points_to<u32>" \
    "word_write|unsafe { *p = 0 };|points_to_<u32>" \
    "byte_read|let _old = unsafe { *_byte };|[_]points_to<u8>" \
    "byte_write|unsafe { *_byte = 0 };|points_to_<u8>"
run_thread_controls boolean bool_pair \
    "bool_read|let _old = unsafe { *p };|[_]points_to<bool>" \
    "bool_write|unsafe { *p = true };|points_to_<bool>" \
    "byte_read|let _old = unsafe { *byte };|[_]points_to<u8>"
run_thread_controls pointer pointer_pair \
    "slot_read|let _old = unsafe { *p };|[_]points_to<*u8>" \
    "slot_write|unsafe { *p = initial };|points_to_<*u8>"
run_thread_controls width width_pair \
    "narrow_read|if mode == 0 { let _old = unsafe { *next }; }|[_]points_to<u8>" \
    "narrow_write|if mode == 1 { unsafe { *next = 2 }; }|points_to_<u8>" \
    "wide_write|if mode >= 2 { unsafe { *wide = 2 }; }|points_to_<u16>"
run_readonly_thread_controls

# [R11-02] End-to-end VeriFast check on exported `receiver_value`/`self_value` pointer CAS interface.
RENAME_BIN="$WORK/bin-rename"
rm -rf "$RENAME_BIN"
cp -a "$TOOLS/bin" "$RENAME_BIN"
RENAME_SPEC="$RENAME_BIN/rust/std/lib.rsspec"
replace_one "$RENAME_SPEC" $'enum Ordering {\n            Relaxed,\n            SeqCst\n        }' \
    'enum Ordering { Relaxed, Release, Acquire, AcqRel, SeqCst }'
replace_one "$RENAME_SPEC" '                    Ordering::Relaxed => false,' \
    $'                    Ordering::Relaxed => false,\n                    Ordering::Release => false,\n                    Ordering::Acquire => false,\n                    Ordering::AcqRel => false,'
cat "$WORK/rename-ptr.rsspec" >> "$RENAME_SPEC"
cat > "$WORK/rename_cas_client.rs" <<'RS'
#![no_std]
#![allow(dead_code)]
use core::sync::atomic::{AtomicPtr, Ordering};

unsafe fn check_old_ptr<'a>(atomic: &'a AtomicPtr<u8>, expected: *mut u8, replacement: *mut u8)
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, std::sync::atomic::thread_pointer_content::<u8>(ref_origin(atomic))) &*& [_]frac_borrow('a, ref_initialized_(atomic)) &*& expected as usize != replacement as usize;
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens false;
{
    let outcome = atomic.compare_exchange(expected, replacement, Ordering::Relaxed, Ordering::Relaxed);
    //@ open std::result::Result_own::<*u8, *u8>(currentThread, outcome);
    /*@ match outcome {
        Result::Ok(v) => {
            assert v as usize == expected as usize;
            open raw_ptr_own::<u8>()(currentThread, v);
        }
        Result::Err(v) => {
            open raw_ptr_own::<u8>()(currentThread, v);
        }
    } @*/
}
RS
RENAME_VF=(
    "$RENAME_BIN/verifast" -shared -verbose 1
    -rustc_arg "@$THREAD_FLAGS"
    -rustc_args "--edition=2024 -Cpanic=unwind -Cdebug-assertions=no"
)
run_expect "receiver_value/self_value CAS client proves old pointer" 0 2 \
    "0 errors found" "Verifying function 'check_old_ptr'" -- \
    "${RENAME_VF[@]}" "$WORK/rename_cas_client.rs"
replace_one "$WORK/rename_cas_client.rs" \
    "assert v as usize == expected as usize;" \
    "assert v as usize == replacement as usize;"
run_expect "receiver_value/self_value CAS client rejects replacement pointer" 1 2 \
    "Verifying function 'check_old_ptr'" "error: Assertion might not hold." -- \
    "${RENAME_VF[@]}" "$WORK/rename_cas_client.rs"
