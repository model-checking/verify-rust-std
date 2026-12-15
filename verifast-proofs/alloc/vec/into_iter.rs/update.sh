#!/usr/bin/env bash
set -euo pipefail
source "$(dirname -- "$0")/suite.sh"

stage=$(mktemp -d)
backup=$(mktemp -d)
declare -a copied_rels=()
cleanup() {
    local rc=$?
    local restore_rc=0 rel
    if (( rc != 0 && ${#copied_rels[@]} > 0 )); then
        for rel in "${copied_rels[@]}"; do
            if cmp -s "$suite/$rel" "$stage/$rel"; then
                if ! cp -- "$backup/$rel" "$suite/$rel"; then
                    restore_rc=1
                fi
            elif ! cmp -s "$suite/$rel" "$backup/$rel"; then
                printf 'Skipping rollback for concurrently modified %s\n' "$rel" >&2
                restore_rc=1
            fi
        done
    fi
    rm -rf -- "$stage" || true
    if (( restore_rc == 0 )); then
        rm -rf -- "$backup" || true
    else
        printf 'Failed to restore snapshots cleanly; backup preserved at %s\n' "$backup" >&2
    fi
    return "$rc"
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
# When VERIFAST_UPDATE_RECORD_DIR is set by a caller (e.g. patch-verifast-proofs.sh),
# verify no concurrent edit occurred before install and record the exact files installed.
record_dir=${VERIFAST_UPDATE_RECORD_DIR:-}
declare -a install_rels=()
for tree in verified with-directives original; do
    [[ -d $stage/$tree ]] || continue
    for file in "${annotated_sources[@]}"; do
        [[ -f $stage/$tree/$file ]] || continue
        if ! cmp -s "$suite/$tree/$file" "$backup/$tree/$file"; then
            printf 'Concurrent modification detected before installing %s/%s; aborting.\n' "$tree" "$file" >&2
            exit 1
        fi
        install_rels+=("$tree/$file")
    done
done

for rel in "${install_rels[@]}"; do
    if [[ -n $record_dir ]]; then
        mkdir -p "$record_dir/orig/${rel%/*}" "$record_dir/post/${rel%/*}"
        cp -- "$backup/$rel" "$record_dir/orig/$rel"
        cp -- "$stage/$rel" "$record_dir/post/$rel"
        printf '%s\0' "$rel" >> "$record_dir/manifest.nul"
    fi
    cp -- "$stage/$rel" "$suite/$rel"
    copied_rels+=("$rel")
done
copied_rels=()
