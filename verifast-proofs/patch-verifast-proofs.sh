#!/bin/bash

set -e -x

cd "$(dirname "$0")"
export PATH=`pwd`:$PATH

snapshot_root=$(mktemp -d)
trap 'rm -rf "$snapshot_root"' EXIT

file_sha256() {
  if command -v sha256sum > /dev/null 2>&1; then
    sha256sum -- "$1" | awk '{print $1}'
  else
    shasum -a 256 -- "$1" | awk '{print $1}'
  fi
}

list_proof_files() {
  local dir="$1"
  local sub
  for sub in original verified with-directives; do
    if [ -e "$dir/$sub" ]; then
      (cd "$dir" && find "$sub" -type f | sort)
    fi
  done
}

# Snapshot all existing files under original/verified/with-directives before running update.sh.
snapshot_dir() {
  local dir="$1"
  local snap="$2"
  rm -rf "$snap"
  mkdir -p "$snap/pre"
  : > "$snap/pre.list"
  local rel
  while IFS= read -r rel; do
    [ -n "$rel" ] || continue
    mkdir -p "$snap/pre/$(dirname "$rel")"
    cp -p "$dir/$rel" "$snap/pre/$rel"
    printf '%s\t%s\n' "$(file_sha256 "$dir/$rel")" "$rel" >> "$snap/pre.list"
  done < <(list_proof_files "$dir")
}

# Record only files created or modified by update.sh so rollback never touches unrelated edits.
record_changes() {
  local dir="$1"
  local snap="$2"
  : > "$snap/changed.list"
  local rel pre_hash post_hash
  while IFS= read -r rel; do
    [ -n "$rel" ] || continue
    post_hash=$(file_sha256 "$dir/$rel")
    if [ -f "$snap/pre/$rel" ]; then
      pre_hash=$(file_sha256 "$snap/pre/$rel")
      if [ "$pre_hash" != "$post_hash" ]; then
        printf 'M\t%s\t%s\n' "$post_hash" "$rel" >> "$snap/changed.list"
      fi
    else
      printf 'A\t%s\t%s\n' "$post_hash" "$rel" >> "$snap/changed.list"
    fi
  done < <(list_proof_files "$dir")
  while IFS=$'\t' read -r pre_hash rel; do
    [ -n "$rel" ] || continue
    if [ ! -e "$dir/$rel" ]; then
      printf 'D\t-\t%s\n' "$rel" >> "$snap/changed.list"
    fi
  done < "$snap/pre.list"
}

# Roll back only files that still match what update.sh wrote; preserve concurrent external edits.
rollback_dir() {
  local dir="$1"
  local snap="$2"
  local conflict=0
  local kind post_hash rel cur_hash
  [ -f "$snap/changed.list" ] || return 0
  while IFS=$'\t' read -r kind post_hash rel; do
    [ -n "$rel" ] || continue
    case "$kind" in
      M)
        if [ -f "$dir/$rel" ]; then
          cur_hash=$(file_sha256 "$dir/$rel")
          if [ "$cur_hash" = "$post_hash" ]; then
            cp -p "$snap/pre/$rel" "$dir/$rel"
          else
            echo "Warning: preserving concurrent edit in $dir/$rel during rollback" >&2
            conflict=1
          fi
        else
          echo "Warning: $dir/$rel was removed concurrently during rollback" >&2
          conflict=1
        fi
        ;;
      A)
        if [ -f "$dir/$rel" ]; then
          cur_hash=$(file_sha256 "$dir/$rel")
          if [ "$cur_hash" = "$post_hash" ]; then
            rm -f "$dir/$rel"
          else
            echo "Warning: preserving concurrently modified file $dir/$rel during rollback" >&2
            conflict=1
          fi
        fi
        ;;
      D)
        if [ ! -e "$dir/$rel" ]; then
          mkdir -p "$dir/$(dirname "$rel")"
          cp -p "$snap/pre/$rel" "$dir/$rel"
        else
          echo "Warning: preserving concurrently recreated $dir/$rel during rollback" >&2
          conflict=1
        fi
        ;;
    esac
  done < "$snap/changed.list"
  return "$conflict"
}

check_clean() {
  local status_out
  status_out=$(git status --porcelain -- "$@") || return 2
  if [ -n "$status_out" ]; then
    return 1
  fi
  return 0
}

# Runs update.sh + verify.sh on one directory.
# Return codes: 0 = updated and verified, 1 = proof update/verify failed (already rolled back), 2 = infra/rollback error.
run_proof_update() {
  local dir="$1"
  local snap="$2"
  snapshot_dir "$dir" "$snap"

  local rc=0
  (cd "$dir" && bash update.sh) || rc=$?
  record_changes "$dir" "$snap"
  if [ "$rc" -ne 0 ]; then
    echo "Proof update failed in $dir (exit $rc); rolling back changes." >&2
    rollback_dir "$dir" "$snap" || return 2
    return 1
  fi

  rc=0
  (cd "$dir" && bash verify.sh) || rc=$?
  if [ "$rc" -ne 0 ]; then
    echo "Proof verification failed in $dir (exit $rc); rolling back changes." >&2
    rollback_dir "$dir" "$snap" || return 2
    return 1
  fi
  return 0
}

patch_proof() {
  local dir="$1"
  local clean_rc=0
  check_clean "$dir" || clean_rc=$?
  if [ "$clean_rc" -eq 2 ]; then
    echo "git status failed for $dir" >&2
    return 1
  elif [ "$clean_rc" -eq 1 ]; then
    echo "Directory $dir not clean. Please commit or stash changes and try again"
    return 0
  fi

  local snap="$snapshot_root/$(tr '/' '_' <<< "$dir")"
  local rc=0
  run_proof_update "$dir" "$snap" || rc=$?
  if [ "$rc" -eq 2 ]; then
    return 1
  fi
  # Clean rollback of a single proof conflict keeps update-subtree.yml running for other proofs.
  return 0
}

patch_proof_pair() {
  local pos_dir="$1"
  local neg_dir="$2"
  local clean_rc=0
  check_clean "$pos_dir" "$neg_dir" || clean_rc=$?
  if [ "$clean_rc" -eq 2 ]; then
    echo "git status failed for ($pos_dir, $neg_dir)" >&2
    return 1
  elif [ "$clean_rc" -eq 1 ]; then
    echo "Proof pair ($pos_dir, $neg_dir) not clean. Please commit or stash changes and try again"
    return 0
  fi

  local pos_snap="$snapshot_root/$(tr '/' '_' <<< "$pos_dir")"
  local neg_snap="$snapshot_root/$(tr '/' '_' <<< "$neg_dir")"
  local rc=0
  run_proof_update "$pos_dir" "$pos_snap" || rc=$?
  if [ "$rc" -eq 2 ]; then
    return 1
  elif [ "$rc" -eq 1 ]; then
    return 0
  fi

  rc=0
  run_proof_update "$neg_dir" "$neg_snap" || rc=$?
  if [ "$rc" -eq 2 ]; then
    rollback_dir "$pos_dir" "$pos_snap" || true
    return 1
  elif [ "$rc" -eq 1 ]; then
    echo "Rolling back $pos_dir because negative proof $neg_dir failed." >&2
    rollback_dir "$pos_dir" "$pos_snap" || return 1
    return 0
  fi
  return 0
}

patch_proof_pair alloc/collections/linked_list.rs alloc/collections/linked_list.rs-negative
patch_proof alloc/raw_vec/mod.rs
patch_proof_pair core/slice/mod.rs core/slice/mod.rs-negative
patch_proof_pair core/slice/rotate.rs core/slice/rotate.rs-negative
