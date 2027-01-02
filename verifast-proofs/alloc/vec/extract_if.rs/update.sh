set -x -e

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  UPSTREAM=../../../../library/alloc/src/vec/extract_if.rs
  git merge-file --diff3 verified/extract_if.rs original/extract_if.rs $UPSTREAM
  cp $UPSTREAM original/extract_if.rs
fi
