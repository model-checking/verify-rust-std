#!/bin/bash

set -euo pipefail
set -x

cd "$(dirname "$0")"
export PATH="$(pwd):$PATH"

patch_proof_group() {
  local -a dirs=("$@")
  local d
  for d in "${dirs[@]}"; do
    if ! git diff --quiet -- "$d" || ! git diff --cached --quiet -- "$d"; then
      echo "Directory not clean: $d. Please stash changes and try again" >&2
      return 1
    fi
  done

  local ok=1
  for d in "${dirs[@]}"; do
    if ! (
      cd "$d"
      bash update.sh
      if [[ "$d" == alloc/collections/btree/* && -z "${VERIFAST_HOME:-}" ]]; then
        bash verify.sh --ci
      else
        bash verify.sh
      fi
    ); then
      ok=0
      break
    fi
  done

  if [[ "$ok" -ne 1 ]]; then
    git restore -- "${dirs[@]}"
    return 1
  fi
}

patch_proof_group alloc/collections/linked_list.rs
patch_proof_group alloc/collections/linked_list.rs-negative
patch_proof_group alloc/raw_vec/mod.rs
if [[ $(uname -sm) == 'Linux x86_64' ]]; then
  patch_proof_group alloc/collections/btree/node.rs alloc/collections/btree/node.rs-negative
fi
