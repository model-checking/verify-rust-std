set -x -e

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  TMP_DIR="$(mktemp -d)"
  trap 'rm -rf "$TMP_DIR"' EXIT

  # Confirm every 1-line UB mutant patch applies cleanly with zero fuzz to verified/into_iter.rs
  for p in mutant1.patch mutant2.patch mutant3.patch mutant4.patch mutant5.patch; do
    cp ../into_iter.rs/verified/into_iter.rs "$TMP_DIR/$p.rs"
    patch -f -N -F 0 "$TMP_DIR/$p.rs" "$p" > /dev/null
  done
fi
