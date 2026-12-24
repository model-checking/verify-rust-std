#!/bin/bash

set -euo pipefail
set -x

cd "$(dirname "$0")"
export PATH="$(pwd):$PATH"

repo_root=$(git rev-parse --show-toplevel)
git_dir=$(git rev-parse --absolute-git-dir)
lock_file="$git_dir/patch-verifast-proofs.lock"
exec 9>"$lock_file"
if ! flock -n 9; then
  echo "Another patch-verifast-proofs.sh run is already active for $repo_root" >&2
  exit 1
fi
ACTIVE_SANDBOX=""
ACTIVE_TMP=""
cleanup_sandbox() {
  if [[ -n "${ACTIVE_TMP:-}" ]]; then
    rm -f -- "$ACTIVE_TMP"
    ACTIVE_TMP=""
  fi
  if [[ -n "${ACTIVE_SANDBOX:-}" ]]; then
    rm -rf -- "$ACTIVE_SANDBOX"
    ACTIVE_SANDBOX=""
  fi
}
trap cleanup_sandbox EXIT

install_candidate_file() {
  local src=$1 dst=$2 rc=0
  ACTIVE_TMP=$(mktemp "$dst.vf-install.XXXXXX") || return $?
  cp -p -- "$src" "$ACTIVE_TMP" || rc=$?
  if [[ "$rc" -eq 0 ]]; then
    mv -f -- "$ACTIVE_TMP" "$dst" || rc=$?
  fi
  if [[ "$rc" -ne 0 ]]; then
    rm -f -- "$ACTIVE_TMP"
    ACTIVE_TMP=""
    return "$rc"
  fi
  ACTIVE_TMP=""
}

hash_file_or_missing() {
  local path=$1
  if [[ -f "$path" ]]; then
    sha256sum -- "$path" | cut -d' ' -f1
  else
    printf 'MISSING\n'
  fi
}

patch_proof_group() {
  local -a dirs=("$@")
  local d
  for d in "${dirs[@]}"; do
    if ! git diff --quiet -- "$d" || ! git diff --cached --quiet -- "$d"; then
      echo "Directory not clean: $d. Please stash changes and try again" >&2
      return 1
    fi
  done

  local -a touched_files=()
  local -A written_hash=()
  local ok=1 rc f cur_hash sandbox="" sibling cand_hash idx
  local -a group_tracked=() cand_changed=()

  for d in "${dirs[@]}"; do
    # Re-verify directory cleanliness immediately before invoking its updater so
    # concurrent user edits made while an earlier directory ran are never touched.
    if ! git diff --quiet -- "$d" || ! git diff --cached --quiet -- "$d"; then
      echo "Directory modified concurrently before update: $d" >&2
      ok=0
      break
    fi

    # Snapshot exact pre-update hashes of all tracked files in $d.
    local -A pre_hash=()
    mapfile -t group_tracked < <(git -C "$repo_root" ls-files -- "verifast-proofs/$d")
    for f in "${group_tracked[@]}"; do
      [[ -n "$f" ]] || continue
      pre_hash[$f]=$(hash_file_or_missing "$repo_root/$f")
    done

    # Run update.sh inside an isolated sandbox copy so:
    # 1) failed/conflicting merges never leave partial writes or conflict markers in the worktree, and
    # 2) updater outputs are attributed solely to the sandbox diff, never to external edits.
    if ! sandbox=$(mktemp -d); then
      ok=0
      break
    fi
    ACTIVE_SANDBOX="$sandbox"
    if ! (
      mkdir -p "$sandbox/verifast-proofs"
      ln -s "$repo_root/library" "$sandbox/library"
      for sibling in "${dirs[@]}"; do
        mkdir -p "$sandbox/verifast-proofs/$(dirname "$sibling")"
        cp -a "$repo_root/verifast-proofs/$sibling" "$sandbox/verifast-proofs/$sibling"
      done
      cd "$sandbox"
      git init -q
      git add verifast-proofs
      git update-ref refs/tags/sandbox-base "$(git write-tree)"
      git symbolic-ref HEAD refs/tags/sandbox-base
    ); then
      cleanup_sandbox
      ok=0
      break
    fi

    rc=0
    ( cd "$sandbox/verifast-proofs/$d" && bash update.sh ) || rc=$?
    if [[ "$rc" -ne 0 ]]; then
      cleanup_sandbox
      ok=0
      break
    fi

    # Collect ONLY files actually modified by update.sh inside the isolated sandbox.
    mapfile -t cand_changed < <(git -C "$sandbox" diff --name-only HEAD -- "verifast-proofs/$d")

    # Verify every target file still matches its pre-update baseline before installing any file.
    local conflict_concurrent=0
    for f in "${cand_changed[@]}"; do
      [[ -n "$f" ]] || continue
      cur_hash=$(hash_file_or_missing "$repo_root/$f")
      if [[ "${pre_hash[$f]:-MISSING}" != "$cur_hash" ]]; then
        echo "Concurrent user edit detected on $f before install; aborting without overwriting" >&2
        conflict_concurrent=1
        break
      fi
    done
    if [[ "$conflict_concurrent" -ne 0 ]]; then
      cleanup_sandbox
      ok=0
      break
    fi

    # Atomically install candidate files; any install I/O error triggers group rollback (REV-02).
    local install_failed=0
    for f in "${cand_changed[@]}"; do
      [[ -n "$f" ]] || continue
      if [[ -f "$sandbox/$f" ]]; then
        if ! cand_hash=$(sha256sum -- "$sandbox/$f" | cut -d' ' -f1); then
          install_failed=1
          break
        fi
        if ! install_candidate_file "$sandbox/$f" "$repo_root/$f"; then
          install_failed=1
          break
        fi
        if [[ -z "${written_hash[$f]+x}" ]]; then
          touched_files+=("$f")
        fi
        written_hash[$f]="$cand_hash"
      else
        if ! rm -f -- "$repo_root/$f"; then
          install_failed=1
          break
        fi
        if [[ -z "${written_hash[$f]+x}" ]]; then
          touched_files+=("$f")
        fi
        written_hash[$f]="DELETED"
      fi
    done
    cleanup_sandbox
    if [[ "$install_failed" -ne 0 ]]; then
      ok=0
      break
    fi

    rc=0
    if [[ "$d" == alloc/collections/btree/* && -z "${VERIFAST_HOME:-}" ]]; then
      ( cd "$d" && bash verify.sh --ci ) || rc=$?
    else
      ( cd "$d" && bash verify.sh ) || rc=$?
    fi
    if [[ "$rc" -ne 0 ]]; then
      ok=0
      break
    fi
  done

  if [[ "$ok" -ne 1 ]]; then
    for ((idx = ${#touched_files[@]} - 1; idx >= 0; idx--)); do
      f=${touched_files[$idx]}
      if [[ "${written_hash[$f]}" == "DELETED" ]]; then
        if [[ ! -e "$repo_root/$f" ]]; then
          git -C "$repo_root" restore -- "$f"
        else
          echo "Preserving external change to $f" >&2
        fi
      elif [[ -f "$repo_root/$f" ]]; then
        cur_hash=$(sha256sum -- "$repo_root/$f" | cut -d' ' -f1)
        if [[ "$cur_hash" == "${written_hash[$f]}" ]]; then
          git -C "$repo_root" restore -- "$f"
        else
          echo "Preserving external edit to $f" >&2
        fi
      fi
    done
    return 1
  fi
}

patch_proof_group alloc/collections/linked_list.rs
patch_proof_group alloc/collections/linked_list.rs-negative
patch_proof_group alloc/raw_vec/mod.rs
if [[ $(uname -sm) == 'Linux x86_64' ]]; then
  patch_proof_group alloc/collections/btree/node.rs alloc/collections/btree/node.rs-negative
fi
