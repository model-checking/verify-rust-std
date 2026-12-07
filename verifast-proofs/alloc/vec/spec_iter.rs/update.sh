set -x -e

write_expected_diff() {
  local label_a="$1"
  local label_b="$2"
  local file_a="$3"
  local file_b="$4"
  local out_file="$5"
  local tmp_file
  tmp_file="$(mktemp "${out_file}.XXXXXX")"
  set +e
  diff -u --label "$label_a" --label "$label_b" "$file_a" "$file_b" > "$tmp_file"
  local rc=$?
  set -e
  if [[ "$rc" -ne 1 ]]; then
    rm -f "$tmp_file"
    echo "ERROR: expected diff exit status 1 for $file_a vs $file_b, got $rc" >&2
    exit 1
  fi
  mv "$tmp_file" "$out_file"
}

if ! git diff --quiet .; then
  echo "Working directory not clean. Please stash your changes and try again"
  false
else
  TMP_DIR="$(mktemp -d)"
  trap 'rm -rf "$TMP_DIR"' EXIT

  for f in spec_extend.rs spec_from_iter.rs; do
    UPSTREAM="../../../../library/alloc/src/vec/$f"
    git merge-file --diff3 "with-directives/$f" "original/$f" "$UPSTREAM"
    git merge-file --diff3 "verified/$f" "original/$f" "$UPSTREAM"
    cp "$UPSTREAM" "original/$f"
    write_expected_diff "original/$f" "with-directives/$f" \
      "original/$f" "with-directives/$f" "with-directives-${f%.rs}.patch"
  done

  UPSTREAM_NESTED="../../../../library/alloc/src/vec/spec_from_iter_nested.rs"
  git merge-file --diff3 verified/spec_from_iter_nested.rs original/spec_from_iter_nested.rs "$UPSTREAM_NESTED"
  cp "$UPSTREAM_NESTED" original/spec_from_iter_nested.rs

  # Verify raw_vec patches still apply cleanly with zero fuzz
  cp ../../raw_vec/mod.rs/with-directives/raw_vec.rs "$TMP_DIR/raw_vec_wd.rs"
  patch -f -N -F 0 "$TMP_DIR/raw_vec_wd.rs" raw_vec_with_directives.patch > /dev/null
  cp ../../raw_vec/mod.rs/verified/raw_vec.rs "$TMP_DIR/raw_vec_ver.rs"
  patch -f -N -F 0 "$TMP_DIR/raw_vec_ver.rs" ../into_iter.rs/raw_vec_verified.patch > /dev/null
  patch -f -N -F 0 "$TMP_DIR/raw_vec_ver.rs" raw_vec_reserve.patch > /dev/null
fi
