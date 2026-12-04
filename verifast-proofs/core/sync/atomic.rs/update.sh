#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Serialize concurrent snapshot updates.
exec 9<.
flock 9

src=../../../../library/core/src
paths=(
    lib.rs
    sync/atomic.rs
    sync/atomic_load_volatile.md
    sync/atomic_store_volatile.md
    intrinsics/mod.rs
)

# Refuse to overwrite uncommitted edits to tracked snapshot files.
if ! git diff --quiet HEAD -- original; then
    echo "Preserve tracked local edits under original/ before updating." >&2
    exit 1
fi

# Refuse to overwrite unexpected or locally edited untracked files under original/.
preflight_tmp=$(mktemp -d "${TMPDIR:-/tmp}/atomic-update-pre.XXXXXXXX")
trap 'rm -rf -- "$preflight_tmp"' EXIT
git ls-files --others -z -- original > "$preflight_tmp/untracked.nul"
while IFS= read -r -d '' rel; do
    mapped=
    for path in "${paths[@]}"; do
        if [[ $rel == "original/${path#sync/}" ]]; then
            mapped=$path
            break
        fi
    done
    if [[ -z $mapped || ! -f $rel || -L $rel ]]; then
        echo "Preserve local snapshot entry before updating: $rel" >&2
        exit 1
    fi
    if cmp -s "$rel" "$src/$mapped"; then
        continue
    fi
    if git cat-file -e "HEAD:library/core/src/$mapped" 2>/dev/null; then
        git show "HEAD:library/core/src/$mapped" > "$preflight_tmp/head.file"
        if cmp -s "$rel" "$preflight_tmp/head.file"; then
            continue
        fi
    fi
    echo "Preserve local snapshot edits before updating: $rel" >&2
    exit 1
done < "$preflight_tmp/untracked.nul"
rm -rf -- "$preflight_tmp"
trap - EXIT

git_dir=$(git rev-parse --path-format=absolute --git-common-dir)
backups="$git_dir/atomic-snapshot-backups"
mkdir -p "$backups"
chmod 700 "$backups"

stage=$(mktemp -d "$backups/.stage.XXXXXXXX")
backup=
temps=()
dirs_to_create=()
declare -A existed_before=()
publishing=0
committed=0
cleaned_up=0

plan_mkdir_p() {
    local d=$1
    local missing=()
    while [[ ! -d $d ]]; do
        missing+=("$d")
        local parent
        parent=$(dirname "$d")
        if [[ $parent == "$d" ]]; then break; fi
        d=$parent
    done
    local i existing already
    for ((i = ${#missing[@]} - 1; i >= 0; i--)); do
        already=0
        for existing in "${dirs_to_create[@]}"; do
            if [[ $existing == "${missing[$i]}" ]]; then
                already=1
                break
            fi
        done
        if [[ $already -eq 0 ]]; then
            dirs_to_create+=("${missing[$i]}")
        fi
    done
}

verify_rollback_state() {
    local path rel dst
    for path in "${paths[@]}"; do
        rel="${path#sync/}"
        dst="original/$rel"
        if [[ ${existed_before[$rel]:-0} -eq 1 ]]; then
            if [[ ! -f $dst || -L $dst ]] || ! cmp -s "$backup/$rel" "$dst"; then
                return 1
            fi
        else
            if [[ -e $dst || -L $dst ]]; then
                return 1
            fi
        fi
    done
    local d
    for d in "${dirs_to_create[@]}"; do
        if [[ -e $d || -L $d ]]; then
            return 1
        fi
    done
    if [[ -d original && -n $(find original -maxdepth 2 \( -name ".update.$$.*" -o -name ".restore.$$.*" \) 2>/dev/null) ]]; then
        return 1
    fi
    return 0
}

cleanup() {
    local rc=$?
    if [[ $cleaned_up -eq 1 ]]; then
        exit "$rc"
    fi
    cleaned_up=1
    set +e
    trap '' INT TERM HUP
    if [[ $committed -eq 0 ]]; then
        local t
        for t in "${temps[@]}"; do
            rm -f -- "$t"
        done
        rm -f -- original/.update.$$.* original/*/.update.$$.* original/.restore.$$.* original/*/.restore.$$.*
        local restore_failed=0
        if [[ -n $backup && $publishing -eq 1 ]]; then
            local path rel dst rtmp
            for path in "${paths[@]}"; do
                rel="${path#sync/}"
                dst="original/$rel"
                if [[ ${existed_before[$rel]:-0} -eq 1 ]]; then
                    if mkdir -p "$(dirname "$dst")" \
                        && rtmp=$(mktemp "$(dirname "$dst")/.restore.$$.XXXXXXXX") \
                        && cp -p "$backup/$rel" "$rtmp" \
                        && mv -f "$rtmp" "$dst"; then
                        :
                    else
                        restore_failed=1
                    fi
                else
                    if ! rm -f -- "$dst"; then
                        restore_failed=1
                    fi
                fi
            done
        fi
        # Sweep again after restore attempts so a failed cp/mv never leaves stray .restore temp files.
        rm -f -- original/.update.$$.* original/*/.update.$$.* original/.restore.$$.* original/*/.restore.$$.*
        local i
        for ((i = ${#dirs_to_create[@]} - 1; i >= 0; i--)); do
            rmdir -- "${dirs_to_create[$i]}" 2>/dev/null || true
        done
        if [[ -n $backup ]]; then
            if [[ $restore_failed -eq 0 ]] && verify_rollback_state; then
                echo "Snapshot update aborted and rolled back. Recovery path: $backup" >&2
            else
                echo "ERROR: Snapshot rollback verification failed. Manual recovery path: $backup" >&2
                if [[ $rc -eq 0 ]]; then rc=1; fi
            fi
        fi
    fi
    rm -rf -- "$stage"
    exit "$rc"
}
on_signal() {
    local sig=$1
    exit "$((128 + sig))"
}
trap cleanup EXIT
trap 'on_signal 1' HUP
trap 'on_signal 2' INT
trap 'on_signal 15' TERM

# Stage and verify all five upstream inputs before modifying original/.
for path in "${paths[@]}"; do
    rel="${path#sync/}"
    dest="original/$rel"
    if [[ -L $dest || ( -e $dest && ! -f $dest ) ]]; then
        echo "Unexpected non-file entry in snapshot path: $dest" >&2
        exit 1
    fi
    if [[ -e $dest ]]; then
        existed_before[$rel]=1
    else
        existed_before[$rel]=0
    fi
    mkdir -p "$stage/$(dirname "$rel")"
    cp -p "$src/$path" "$stage/$rel"
    if ! cmp -s "$src/$path" "$stage/$rel"; then
        echo "Upstream source changed while staging: $path" >&2
        exit 1
    fi
done

# Retain a permanent backup outside the worktree and announce it before any live write.
backup=$(mktemp -d "$backups/original.XXXXXXXX")
if [[ -d original ]]; then
    cp -a original/. "$backup/"
fi
echo "Previous snapshot retained. Recovery path: $backup" >&2

# Plan all missing directories BEFORE creating any of them so signals mid-mkdir still roll back cleanly.
for path in "${paths[@]}"; do
    rel="${path#sync/}"
    plan_mkdir_p "$(dirname "original/$rel")"
done
for d in "${dirs_to_create[@]}"; do
    mkdir "$d"
done

# Prepare all five per-file temp copies in original/ before replacing any live path.
declare -A staged_temps=()
for path in "${paths[@]}"; do
    rel="${path#sync/}"
    dest="original/$rel"
    tmp=$(mktemp "$(dirname "$dest")/.update.$$.XXXXXXXX")
    temps+=("$tmp")
    cp -p "$stage/$rel" "$tmp"
    staged_temps[$rel]=$tmp
done

# Mark publish phase BEFORE the first rename so a signal or error at any point replays full rollback.
publishing=1
for path in "${paths[@]}"; do
    rel="${path#sync/}"
    dest="original/$rel"
    mv -f "${staged_temps[$rel]}" "$dest"
done

bash check-sources.sh
committed=1
