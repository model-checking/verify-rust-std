#!/bin/bash

set -e -x

cd "$(dirname "$0")"
export PATH=`pwd`:$PATH

patch_proof() {
  if ! git diff --quiet .; then
    echo "Directory not clean. Please stash changes and try again"
  else
    bash update.sh && bash verify.sh || git restore .
  fi
}

patch_paired_proof() {
  local pos=$1
  local neg=$2
  if ! git diff --quiet "$pos" "$neg" || ! git diff --cached --quiet "$pos" "$neg"; then
    echo "Directory not clean. Please stash changes and try again"
    return 1
  fi

  local record
  record=$(mktemp -d)
  record=$(cd -- "$record" && pwd -P)
  local rc=0

  (cd "$pos" && VERIFAST_UPDATE_RECORD_DIR="$record/$pos" bash update.sh) || rc=$?
  if (( rc == 0 )); then
    (cd "$neg" && VERIFAST_UPDATE_RECORD_DIR="$record/$neg" bash update.sh) || rc=$?
  fi

  if (( rc == 0 )); then
    (cd "$pos" && bash verify.sh) || rc=$?
  fi
  if (( rc == 0 )); then
    (cd "$neg" && bash verify.sh) || rc=$?
  fi

  if (( rc != 0 )); then
    local restore_err=0 dir rel target
    for dir in "$pos" "$neg"; do
      [[ -f "$record/$dir/manifest.nul" ]] || continue
      while IFS= read -r -d '' rel; do
        target="$dir/$rel"
        if cmp -s "$target" "$record/$dir/orig/$rel"; then
          continue
        elif cmp -s "$target" "$record/$dir/post/$rel"; then
          if ! cp -- "$record/$dir/orig/$rel" "$target"; then
            restore_err=1
          fi
        else
          echo "Skipping rollback for concurrently modified file: $target" >&2
          restore_err=1
        fi
      done < "$record/$dir/manifest.nul"
    done
    if (( restore_err == 0 )); then
      rm -rf -- "$record" || echo "Warning: failed to remove $record" >&2
    else
      echo "Rollback incomplete; backup preserved at $record" >&2
    fi
    return "$rc"
  fi

  rm -rf -- "$record" || echo "Warning: failed to remove $record" >&2
}

pushd alloc/collections/linked_list.rs
  patch_proof
popd
pushd alloc/collections/linked_list.rs-negative
  patch_proof
popd
pushd alloc/raw_vec/mod.rs
  patch_proof
popd
patch_paired_proof alloc/vec/into_iter.rs alloc/vec/into_iter.rs-negative
