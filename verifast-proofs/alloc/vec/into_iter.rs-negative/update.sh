set -x -e

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  TMP_DIR="$(mktemp -d)"
  trap 'rm -rf "$TMP_DIR"' EXIT

  # Confirm every negative mutant patch applies cleanly with zero fuzz to verified/into_iter.rs
  for p in mutant*.patch; do
    cp ../into_iter.rs/verified/into_iter.rs "$TMP_DIR/$p.rs"
    patch -f -N -F 0 "$TMP_DIR/$p.rs" "$p" > /dev/null
  done
fi
