set -x -e

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  UPSTREAM=../../../../library/alloc/src/rcs/arc.rs
  git merge-file --diff3 with-directives/arc.rs original/arc.rs $UPSTREAM
  git merge-file --diff3 verified/arc.rs original/arc.rs $UPSTREAM
  cp $UPSTREAM original/arc.rs
  diff -u original/arc.rs <(sed 's|/\*@~mut@\*/ ||g; s|/\*@~mut@\*/||g' with-directives/arc.rs) | sed '1,2d' > compat.patch || true
fi
