#!/bin/bash
set -x -e

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  UPSTREAM=../../../../../../library/core/src/slice/sort/shared/smallsort.rs
  git merge-file --diff3 with-directives/slice/sort/shared/smallsort.rs original/slice/sort/shared/smallsort.rs "$UPSTREAM"
  git merge-file --diff3 verified/slice/sort/shared/smallsort.rs original/slice/sort/shared/smallsort.rs "$UPSTREAM"
  git merge-file --diff3 verified_default/slice/sort/shared/smallsort.rs original/slice/sort/shared/smallsort.rs "$UPSTREAM"
  cp "$UPSTREAM" original/slice/sort/shared/smallsort.rs
fi
