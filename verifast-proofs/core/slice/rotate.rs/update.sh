set -x -e

if [ -n "$(git status --porcelain .)" ]; then
  echo "Working directory not clean (modified, staged, or untracked files present). Please commit or stash your changes and try again"
  exit 2
else
  UPSTREAM=../../../../library/core/src/slice/rotate.rs
  tmp_dir=$(mktemp -d)
  trap 'rm -rf "$tmp_dir"' EXIT
  cp verified/rotate.rs "$tmp_dir/verified.rs"
  git merge-file --diff3 "$tmp_dir/verified.rs" original/rotate.rs "$UPSTREAM"
  cp "$tmp_dir/verified.rs" verified/rotate.rs
  cp "$UPSTREAM" original/rotate.rs
fi
