#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

neg_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
pos_dir=$(cd -- "$neg_dir/../node.rs" && pwd -P)

if ! git -C "$neg_dir" diff --quiet HEAD -- .; then
    printf 'Reconcile local changes in %s before updating.\n' "$neg_dir" >&2
    exit 1
fi

work_dir=$(mktemp -d)
trap 'rm -rf -- "$work_dir"' EXIT
cp -a "$pos_dir/original" "$pos_dir/verified" "$work_dir/"

# Verify every negative mutation patch still applies cleanly to ../node.rs/verified.
checked=0
while IFS=$'\t' read -r id engine target_file focus_anchor expected_regex description; do
    [[ "$id" == "id" || -z "$id" ]] && continue
    patch_file="$neg_dir/cases/$id.patch"
    if [[ ! -f "$patch_file" ]]; then
        printf 'Missing negative patch file: %s\n' "$patch_file" >&2
        exit 1
    fi
    if ! git -C "$work_dir" apply --check "$patch_file"; then
        printf 'Negative patch %s no longer applies cleanly to %s\n' "$id" "$pos_dir" >&2
        exit 1
    fi
    checked=$((checked + 1))
done < "$neg_dir/cases.tsv"

printf 'Validated %d negative mutation patches against %s\n' "$checked" "$pos_dir"
