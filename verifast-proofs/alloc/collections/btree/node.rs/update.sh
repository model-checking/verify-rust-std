#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

if ! git diff --quiet HEAD -- original verified || ! git diff --cached --quiet HEAD -- original verified; then
    printf 'Reconcile local changes in original/ and verified/ before updating.\n' >&2
    exit 1
fi

stage=$(mktemp -d)
ACTIVE_TMP=""
INSTALL_COMPLETE=0
declare -a installed_rels=()
declare -A installed_hash=()

cleanup_and_rollback() {
    local exit_rc=$?
    if [[ -n "${ACTIVE_TMP:-}" ]]; then
        rm -f -- "$ACTIVE_TMP"
        ACTIVE_TMP=""
    fi
    if [[ "$INSTALL_COMPLETE" -ne 1 && ${#installed_rels[@]} -gt 0 ]]; then
        local idx rel cur restore_tmp
        for ((idx = ${#installed_rels[@]} - 1; idx >= 0; idx--)); do
            rel=${installed_rels[$idx]}
            if [[ -f "$rel" && -f "$stage/backup/$rel" ]]; then
                cur=$(sha256sum -- "$rel" | cut -d' ' -f1 2>/dev/null || true)
                if [[ "$cur" == "${installed_hash[$rel]}" ]]; then
                    if restore_tmp=$(mktemp "$rel.vf-restore.XXXXXX" 2>/dev/null); then
                        if cp -p -- "$stage/backup/$rel" "$restore_tmp" 2>/dev/null && mv -f -- "$restore_tmp" "$rel" 2>/dev/null; then
                            continue
                        fi
                        rm -f -- "$restore_tmp"
                    fi
                    cp -p -- "$stage/backup/$rel" "$rel" 2>/dev/null || true
                fi
            fi
        done
    fi
    rm -rf -- "$stage"
    exit "$exit_rc"
}
trap cleanup_and_rollback EXIT
mkdir -p "$stage/original" "$stage/verified" "$stage/upstream" "$stage/backup/original" "$stage/backup/verified"

declare -A base_hash=()
declare -a changed_sources=()
upstream=../../../../../library/alloc/src/collections/btree

# Snapshot all baselines and upstream inputs once upfront so merges and original copies
# always use identical upstream bytes (REV-05) and install failures can roll back cleanly (REV-02).
for source in node.rs borrow.rs mem.rs; do
    base_hash["original/$source"]=$(sha256sum -- "original/$source" | cut -d' ' -f1)
    base_hash["verified/$source"]=$(sha256sum -- "verified/$source" | cut -d' ' -f1)
    cp -p -- "original/$source" "$stage/backup/original/$source"
    cp -p -- "verified/$source" "$stage/backup/verified/$source"
    cp -- "$upstream/$source" "$stage/upstream/$source"
done

# Stage all three-way merges out-of-place first so any conflict leaves the worktree untouched.
for source in node.rs borrow.rs mem.rs; do
    if ! cmp -s "$stage/upstream/$source" "original/$source"; then
        git merge-file -p --diff3 "verified/$source" "original/$source" "$stage/upstream/$source" > "$stage/verified/$source"
        cp -- "$stage/upstream/$source" "$stage/original/$source"
        changed_sources+=("$source")
    fi
done

# Re-verify every target and upstream snapshot before installing any file.
for source in "${changed_sources[@]}"; do
    if ! cmp -s "$stage/upstream/$source" "$upstream/$source"; then
        printf 'Upstream %s changed during update; aborting so you can retry cleanly.\n' "$source" >&2
        exit 1
    fi
    for rel in "verified/$source" "original/$source"; do
        cur=$(sha256sum -- "$rel" | cut -d' ' -f1)
        if [[ "$cur" != "${base_hash[$rel]}" ]]; then
            printf 'Concurrent modification detected on %s before install; aborting.\n' "$rel" >&2
            exit 1
        fi
    done
done

# Atomically install staged files via same-directory temp rename; any failure rolls back via EXIT trap.
for source in "${changed_sources[@]}"; do
    for rel in "verified/$source" "original/$source"; do
        cand_hash=$(sha256sum -- "$stage/$rel" | cut -d' ' -f1)
        tmp=$(mktemp "$rel.vf-tmp.XXXXXX")
        ACTIVE_TMP="$tmp"
        cp -p -- "$stage/$rel" "$tmp"
        mv -f -- "$tmp" "$rel"
        ACTIVE_TMP=""
        installed_rels+=("$rel")
        installed_hash[$rel]="$cand_hash"
    done
done
INSTALL_COMPLETE=1
