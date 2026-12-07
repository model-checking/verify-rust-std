#!/usr/bin/env bash
set -e -x

cd "$(dirname "$0")"
REPO_ROOT="../../../../.."

cp "$REPO_ROOT/library/alloc/src/collections/vec_deque/mod.rs" original/vec_deque_mod.rs
cp "$REPO_ROOT/library/alloc/src/collections/vec_deque/drain.rs" original/drain.rs
cp "$REPO_ROOT/library/alloc/src/collections/vec_deque/iter.rs" original/iter.rs
cp "$REPO_ROOT/library/alloc/src/collections/vec_deque/iter_mut.rs" original/iter_mut.rs
python3 sync_raw_vec.py
