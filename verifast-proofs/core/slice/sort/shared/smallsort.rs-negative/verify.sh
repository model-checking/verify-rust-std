#!/usr/bin/env bash
set -eo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
export VFVERSION=26.10
. ../../../../../setup-verifast-home
set +x
set -u

proof=$(cd ../smallsort.rs && pwd)
tmpdir=$(mktemp -d)
trap 'rm -rf -- "$tmpdir"' EXIT
trap 'exit 124' TERM
trap 'exit 130' INT

run_case() {
    local id=$1 target error_pattern diagnostic post_line
    local source="$proof/verified/default_impls"
    case $id in
        N01) target=swap_if_less; error_pattern='Pointer may be out of bounds.*pointer_within_limits\(ptr_add_\(v_base, \(b_pos \+ 1\), T_typeid\)' ;;
        N02) target=insert_tail; error_pattern='Cannot prove 0 < \(hole - 1\)' ;;
        N03) target=insert_tail; error_pattern='No matching heap chunks: points_to<T>\(ptr_add_\(begin, \(hole - 1\)' ;;
        N04) target=sort4_stable; error_pattern='No matching heap chunks: points_to_<T>\(v_base,' ;;
        N05) target=sort4_stable; error_pattern='Cannot prove.*is_perm.*vmin.*vmin' ;;
        N06) target=sort4_stable; error_pattern='Cannot prove.*is_sorted.*vmin.*vhi.*vlo.*vmax' ;;
        N07) target=small_sort_general_with_scratch; error_pattern='No matching heap chunks: array_<T>.*\+ 4\), T_typeid\), 8,' ;;
        N08) target=merge_down; error_pattern='Pointer may be out of bounds.*pointer_within_limits.*dst, \(0 - 1\)' ;;
        N09) target=bidirectional_merge; error_pattern='Cannot prove.*get_pointer_address\(left_end\)' ;;
        N10) target=sort13_optimal; error_pattern='No matching heap chunks: .*cswap_step.*, 5, 6,' ;;
        N11) target=safety_mode_witness; error_pattern='No matching heap chunks: points_to<i32>.*ref_origin' ;;
        N12) target=small_sort_network; error_pattern='^ERROR: .*small_sort_network,.*USizeValue [0-9]+ 18\].*USizeValue [0-9]+ 17\] are not equal'; source="$proof/with-directives" ;;
        *) printf 'Unknown smallsort case %s\n' "$id" >&2; return 1 ;;
    esac

    local work="$tmpdir/$id"
    local unit="$work/src"
    mkdir -- "$work" || return
    cp -R -- "$source" "$unit" || return
    ln -s "$proof/sort_theory.rs" "$work/sort_theory.rs" || return
    cp -- "$proof/comparator_witnesses.rs" "$work/" || return
    local patch_dir="$unit"
    if [[ $id == N11 ]]; then
        patch_dir="$work"
    fi
    patch --batch --forward --fuzz=0 --no-backup-if-mismatch -d "$patch_dir" -p1 < "cases/$id.patch" || return
    if ! (
        ulimit -v 6291456 || exit 1
        timeout 120s rustc +nightly-2026-09-25 --edition 2024 --crate-type lib --emit=metadata \
            "$unit/lib.rs" -o "$unit/lib.rmeta"
    ) > "$unit/metadata.log" 2>&1; then
        printf '%s failed to type-check\n' "$id" >&2
        cat "$unit/metadata.log" >&2
        return 1
    fi
    printf '%s rustc metadata exit 0\n' "$id"

    local status=0
    local log="$unit/result.log"
    if [[ $id == N12 ]]; then
        (
            ulimit -v 6291456 || exit 1
            timeout 120s "$VERIFAST_HOME/bin/refinement-checker" --rustc-args "--edition 2024" \
                "$proof/with-directives/lib.rs" "$unit/lib.rs"
        ) > "$log" 2>&1 || status=$?
    else
        local file="$unit/smallsort.rs"
        if [[ $id == N11 ]]; then
            file="$unit/../comparator_witnesses.rs"
        fi
        local line
        line=$(awk -v target="$target" '
            $0 ~ ("^[[:space:]]*(pub([(]crate[)])?[[:space:]]+)?(unsafe[[:space:]]+)?fn[[:space:]]+" target "[<(]") {
                print NR
                count++
            }
            END { if (count != 1) exit 1 }
        ' "$file") || return
        if [[ $id == N06 ]]; then
            post_line=$(awk -v start="$line" '
                NR > start && /is_sorted\(less, output\)/ { print NR; exit }
            ' "$file")
            test -n "$post_line" || return
        fi
        (
            ulimit -v 6291456 || exit 1
            timeout 120s "$VERIFAST_HOME/bin/verifast" -rustc_args "--edition 2024 --cfg verifast_smallsort_witnesses" \
                -skip_specless_fns -ignore_unwind_paths -extern_spec "=$proof/std_extra.rsspec" \
                -focus "$file:$line" -allow_dead_code -verbose 1 \
                "$unit/lib.rs"
        ) > "$log" 2>&1 || status=$?
        error_pattern="error:.*($error_pattern)"
    fi

    if [[ $id == N06 ]]; then
        diagnostic=$(grep -F "$file($post_line," "$log" | grep -m 1 -E "$error_pattern") || true
    else
        diagnostic=$(grep -m 1 -E "$error_pattern" "$log") || true
    fi
    if [[ $status -ne 1 || -z $diagnostic ]] || ! grep -q "$target" "$log"; then
        printf '%s expected a proof failure in %s, got exit %s\n' "$id" "$target" "$status" >&2
        grep -m 4 -E 'error:|0 errors found|No refinement errors found' "$log" >&2 ||
            tail -n 16 "$log" >&2
        return 1
    fi
    printf '%s rejected at %s (exit %s)\n' "$id" "$target" "$status"
    printf '%s\n' "$diagnostic"
}

if [[ $# -eq 0 ]]; then
    set -- N01 N02 N03 N04 N05 N06 N07 N08 N09 N10 N11 N12
fi

failed=0
for id do
    run_case "$id" || failed=1
done
exit "$failed"
