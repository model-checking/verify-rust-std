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
  if ! git diff --quiet "$pos" "$neg"; then
    echo "Directory not clean. Please stash changes and try again"
  else
    (
      (cd "$pos" && bash update.sh && bash verify.sh) &&
      (cd "$neg" && bash update.sh && bash verify.sh)
    ) || git restore "$pos" "$neg"
  fi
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
