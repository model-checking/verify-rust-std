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
    "iter_mut.rs:../../../../../library/alloc/src/collections/vec_deque/iter_mut.rs"; do
    local_name="${pair%%:*}"
    upstream="${pair#*:}"
    git merge-file --diff3 "verified/$local_name" "original/$local_name" "$upstream"
    if [[ ! -L "with-directives/$local_name" ]]; then
      git merge-file --diff3 "with-directives/$local_name" "original/$local_name" "$upstream"
    fi
    cp "$upstream" "original/$local_name"
  done
  # raw_vec_mod.rs in original/ and with-directives/ symlink to ../../raw_vec/mod.rs/;
  # regenerate verified/raw_vec_mod.rs deterministically from it:
  python3 sync_raw_vec.py
fi
