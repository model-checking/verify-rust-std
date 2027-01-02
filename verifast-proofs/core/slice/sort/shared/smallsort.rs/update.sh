set -x -e

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  UPSTREAM=../../../../../../library/core/src/slice/sort/shared/smallsort.rs
  git merge-file --diff3 with-directives/smallsort.rs original/smallsort.rs $UPSTREAM
  git merge-file --diff3 rewritten/smallsort.rs original/smallsort.rs $UPSTREAM
  git merge-file --diff3 verified/smallsort.rs original/smallsort.rs $UPSTREAM
  git merge-file --diff3 verified-defaults/smallsort.rs original/smallsort.rs $UPSTREAM
  cp $UPSTREAM original/smallsort.rs
fi
