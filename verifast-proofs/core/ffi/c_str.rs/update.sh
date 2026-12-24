#!/bin/bash
set -x -e

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  UPSTREAM=../../../../library/core/src/ffi/c_str.rs
  git merge-file --diff3 with-directives/c_str.rs original/c_str.rs $UPSTREAM
  git merge-file --diff3 verified/c_str.rs original/c_str.rs $UPSTREAM
  cp $UPSTREAM original/c_str.rs
  diff -U3 original/c_str.rs with-directives/c_str.rs | tail -n +3 > compat.patch || true
fi
