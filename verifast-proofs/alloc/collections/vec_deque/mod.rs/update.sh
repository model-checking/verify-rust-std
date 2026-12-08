#!/usr/bin/env bash
set -x -e

cd "$(dirname "$0")"

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  for pair in \
    "vec_deque_mod.rs:../../../../../library/alloc/src/collections/vec_deque/mod.rs" \
    "drain.rs:../../../../../library/alloc/src/collections/vec_deque/drain.rs" \
    "iter.rs:../../../../../library/alloc/src/collections/vec_deque/iter.rs" \
    "iter_mut.rs:../../../../../library/alloc/src/collections/vec_deque/iter_mut.rs" \
    "raw_vec_mod.rs:../../../../../library/alloc/src/raw_vec/mod.rs"; do
    local_name="${pair%%:*}"
    upstream="${pair#*:}"
    git merge-file --diff3 "with-directives/$local_name" "original/$local_name" "$upstream"
    if [[ "$local_name" != "raw_vec_mod.rs" ]]; then
      git merge-file --diff3 "verified/$local_name" "original/$local_name" "$upstream"
    fi
    cp "$upstream" "original/$local_name"
  done
  python3 sync_raw_vec.py
fi
