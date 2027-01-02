set -x -e

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  TMP_DIR="$(mktemp -d)"
  trap 'rm -rf "$TMP_DIR"' EXIT

  # Confirm every negative mutant patch applies cleanly with zero fuzz
  for pair in \
    "mutant1_vacuous_extract_if_own.patch:extract_if.rs" \
    "mutant2_vacuous_vec_own.patch:lib.rs" \
    "mutant3_vacuous_extract_if_fbc.patch:extract_if.rs" \
    "mutant4_uninit_set_len.patch:extract_if.rs"
  do
    p="${pair%%:*}"
    f="${pair##*:}"
    cp "../extract_if.rs/verified/$f" "$TMP_DIR/$p.rs"
    patch -f -N -F 0 "$TMP_DIR/$p.rs" "$p" > /dev/null
  done
fi
