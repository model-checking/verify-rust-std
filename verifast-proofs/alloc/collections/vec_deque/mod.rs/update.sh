#!/usr/bin/env bash
set -eu -o pipefail

cd "$(dirname "$0")"
src=../../../../../library/alloc/src
sources=(
    raw_vec/mod.rs
    collections/vec_deque/mod.rs
    collections/vec_deque/drain.rs
    collections/vec_deque/iter.rs
    collections/vec_deque/iter_mut.rs
)
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT

# Resolve every three-way merge before installing any updated source.
for file in "${sources[@]}"; do
    if cmp -s "original/$file" "$src/$file"; then continue; fi
    mkdir -p "$stage/original/${file%/*}" "$stage/verified/${file%/*}"
    cp "$src/$file" "$stage/original/$file"
    for tree in verified with-directives; do
        [[ -f "$tree/$file" ]] || continue
        mkdir -p "$stage/$tree/${file%/*}"
        if ! git merge-file -p "$tree/$file" "original/$file" "$stage/original/$file" > "$stage/$tree/$file"; then
            printf 'Merge conflict in %s/%s. No copies were updated.\n' "$tree" "$file" >&2
            exit 1
        fi
    done
done

for file in "${sources[@]}"; do
    if [[ -f "$stage/original/$file" ]]; then
        cp "$stage/verified/$file" "verified/$file"
        if [[ -f "$stage/with-directives/$file" ]]; then
            cp "$stage/with-directives/$file" "with-directives/$file"
        fi
        cp "$stage/original/$file" "original/$file"
    fi
done
