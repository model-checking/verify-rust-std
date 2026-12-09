#!/usr/bin/env bash
set -e -x

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash changes and try again"
  false
else
  UPSTREAM_ITER=../../../../library/core/src/slice/iter.rs
  UPSTREAM_MACROS=../../../../library/core/src/slice/iter/macros.rs
  git merge-file --diff3 verified/slice/iter.rs original/slice/iter.rs "$UPSTREAM_ITER"
  cp "$UPSTREAM_ITER" original/slice/iter.rs
  git merge-file --diff3 verified/slice/iter/macros.rs original/slice/iter/macros.rs "$UPSTREAM_MACROS"
  cp "$UPSTREAM_MACROS" original/slice/iter/macros.rs
fi
