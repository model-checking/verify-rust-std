#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "$0")/suite.sh"

stage=$(mktemp -d)
backup=$(mktemp -d)
installed=0
cleanup() {
    local rc=$?
    if (( rc != 0 && installed == 1 )); then
        for tree in verified with-directives original; do
            if [[ -d $backup/$tree ]]; then
                cp -R -- "$backup/$tree/." "$suite/$tree/" || true
            fi
        done
    fi
    rm -rf -- "$stage" "$backup"
}
trap cleanup EXIT

# Prepare every merge and backup before installing any updated snapshot.
for file in "${annotated_sources[@]}"; do
    if cmp -s "$suite/original/$file" "$alloc_src/$file"; then continue; fi
    mkdir -p "$stage/original/${file%/*}" "$backup/original/${file%/*}"
    cp -- "$alloc_src/$file" "$stage/original/$file"
    cp -- "$suite/original/$file" "$backup/original/$file"
    for tree in verified with-directives; do
        [[ -f $suite/$tree/$file ]] || continue
        mkdir -p "$stage/$tree/${file%/*}" "$backup/$tree/${file%/*}"
        cp -- "$suite/$tree/$file" "$backup/$tree/$file"
        if ! git merge-file -p "$suite/$tree/$file" "$suite/original/$file" "$alloc_src/$file" > "$stage/$tree/$file"; then
            printf 'Merge conflict in %s/%s. No copies were updated.\n' "$tree" "$file" >&2
            exit 1
        fi
    done
done

# Install derived trees first and `original/` last so an interrupted run stays
# re-runnable and any copy error restores the prior snapshots via EXIT trap.
installed=1
for tree in verified with-directives original; do
    if [[ -d $stage/$tree ]]; then
        cp -R -- "$stage/$tree/." "$suite/$tree/"
    fi
done
installed=0
