#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
proof=../smallsort.rs
STAGE_DIR=$(mktemp -d -- "$PWD/.update.XXXXXX")
trap 'rm -rf -- "$STAGE_DIR"' EXIT
trap 'exit 143' TERM
trap 'exit 130' INT

for id in N{01..12}; do
    patch_file="cases/$id.patch"
    unit="$STAGE_DIR/$id"
    base="$proof/verified/default_impls"
    files=(lib.rs smallsort.rs)
    case $id in
        N11) base="$proof"; files=(comparator_witnesses.rs) ;;
        N12) base="$proof/with-directives" ;;
    esac
    mkdir -- "$unit"
    for name in "${files[@]}"; do
        cp -- "$base/$name" "$unit/"
    done
    patch --batch --forward --fuzz=0 --no-backup-if-mismatch -d "$unit" -p1 < "$patch_file"
    for name in "${files[@]}"; do
        status=0
        diff -u --label "a/$name" --label "b/$name" "$base/$name" "$unit/$name" \
            >> "$STAGE_DIR/$id.patch" || status=$?
        test "$status" -le 1
    done
    test -s "$STAGE_DIR/$id.patch"
done

for id in N{01..12}; do
    if ! cmp -s -- "$STAGE_DIR/$id.patch" "cases/$id.patch"; then
        mv -f -- "$STAGE_DIR/$id.patch" "cases/$id.patch"
    fi
done
