set -x -e

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  UPSTREAM_VEC=../../../../library/alloc/src/vec/mod.rs
  UPSTREAM_SEW=../../../../library/alloc/src/vec/spec_extend_with.rs
  UPSTREAM_SLOD=../../../../library/alloc/src/vec/set_len_on_drop.rs

  git merge-file --diff3 verified/vec_mod.rs original/vec_mod.rs "$UPSTREAM_VEC"
  cp "$UPSTREAM_VEC" original/vec_mod.rs

  git merge-file --diff3 with-directives/spec_extend_with.rs original/spec_extend_with.rs "$UPSTREAM_SEW"
  git merge-file --diff3 verified/spec_extend_with.rs original/spec_extend_with.rs "$UPSTREAM_SEW"
  git merge-file --diff3 verified/spec_extend_with_trivial.rs original/spec_extend_with.rs "$UPSTREAM_SEW"
  cp "$UPSTREAM_SEW" original/spec_extend_with.rs

  git merge-file --diff3 verified/set_len_on_drop.rs original/set_len_on_drop.rs "$UPSTREAM_SLOD"
  cp "$UPSTREAM_SLOD" original/set_len_on_drop.rs

  # Keep verified/raw_vec_mod.rs synchronized with the accepted Ch19 RawVec proof
  python3 sync_raw_vec.py
fi
