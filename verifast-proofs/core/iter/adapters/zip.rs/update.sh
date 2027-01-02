#!/usr/bin/env bash
set -e -x

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  UPSTREAM=../../../../../library/core/src/iter/adapters/zip.rs
  git merge-file --diff3 verified/zip.rs original/zip.rs "$UPSTREAM"
  cp "$UPSTREAM" original/zip.rs
fi
