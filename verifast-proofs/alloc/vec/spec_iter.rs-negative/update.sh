set -x -e

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  TMP_DIR="$(mktemp -d)"
  trap 'rm -rf "$TMP_DIR"' EXIT

  # Confirm every 1-line UB mutant patch applies cleanly with zero fuzz
  for pair in "mutant1.patch:spec_from_iter_nested.rs" "mutant2.patch:spec_from_iter.rs" "mutant3.patch:spec_extend.rs" "mutant4.patch:lib.rs"; do
    p="${pair%%:*}"
    f="${pair##*:}"
    cp "../spec_iter.rs/verified/$f" "$TMP_DIR/$p.rs"
    patch -f -N -F 0 "$TMP_DIR/$p.rs" "$p" > /dev/null
  done
fi
