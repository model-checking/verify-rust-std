#!/bin/bash
set -x -e

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  UPSTREAM=../../../../../../library/core/src/slice/sort/shared/smallsort.rs
  git merge-file --diff3 with-directives/smallsort.rs original/smallsort.rs "$UPSTREAM"
  git merge-file --diff3 verified/default_impls/smallsort.rs original/smallsort.rs "$UPSTREAM"
  git merge-file --diff3 verified/specialized_impls/smallsort.rs original/smallsort.rs "$UPSTREAM"
  cp "$UPSTREAM" original/smallsort.rs
  DIFF_RC=0
  diff -u --label original/smallsort.rs --label with-directives/smallsort.rs \
    original/smallsort.rs with-directives/smallsort.rs > with-directives.patch || DIFF_RC=$?
  test "$DIFF_RC" -eq 1
fi
