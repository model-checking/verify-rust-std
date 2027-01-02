set -x -e

if [ -n "$(git status --porcelain .)" ]; then
  echo "Working directory not clean (modified, staged, or untracked files present). Please commit or stash your changes and try again"
  exit 2
else
  UPSTREAM=../../../../library/core/src/slice/mod.rs
  tmp_dir=$(mktemp -d)
  trap 'rm -rf "$tmp_dir"' EXIT
  cp verified/slice/mod.rs "$tmp_dir/verified.rs"
  git merge-file --diff3 "$tmp_dir/verified.rs" original/slice/mod.rs "$UPSTREAM"
  cp "$tmp_dir/verified.rs" verified/slice/mod.rs
  cp "$UPSTREAM" original/slice/mod.rs
fi
