set -x -e

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  TMP_DIR="$(mktemp -d)"
  trap 'rm -rf "$TMP_DIR"' EXIT

  # Confirm every negative mutant patch applies cleanly with zero fuzz
  for pair in \
    "mutant1.patch:../spec_iter.rs/verified/spec_from_iter_nested.rs" \
    "mutant2.patch:../spec_iter.rs/verified/spec_from_iter.rs" \
    "mutant3.patch:../spec_iter.rs/verified/spec_extend.rs" \
    "mutant4.patch:../spec_iter.rs/verified/lib.rs" \
    "mutant5_vacuous_vec_own.patch:../spec_iter.rs/verified/lib.rs" \
    "mutant6_vacuous_vec_parts.patch:../spec_iter.rs/verified/lib.rs" \
    "mutant7_vacuous_into_iter_own.patch:../into_iter.rs/verified/into_iter.rs" \
    "mutant8_vacuous_trivial_clone_slice_pre.patch:../spec_iter.rs/verified/lib.rs"
  do
    p="${pair%%:*}"
    f="${pair##*:}"
    cp "$f" "$TMP_DIR/$p.rs"
    patch -f -N -F 0 "$TMP_DIR/$p.rs" "$p" > /dev/null
  done
fi
