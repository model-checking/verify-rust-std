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
  UPSTREAM=../../../../library/alloc/src/vec/into_iter.rs
  TMP_DIR="$(mktemp -d)"
  trap 'rm -rf "$TMP_DIR"' EXIT

  git merge-file --diff3 with-directives/into_iter.rs original/into_iter.rs "$UPSTREAM"
  git merge-file --diff3 verified/into_iter.rs original/into_iter.rs "$UPSTREAM"
  cp "$UPSTREAM" original/into_iter.rs

  write_expected_diff original/into_iter.rs with-directives/into_iter.rs \
    original/into_iter.rs with-directives/into_iter.rs with-directives.patch

  # Verify raw_vec_verified.patch still applies cleanly to accepted Ch. 19 raw_vec.rs
  cp ../../raw_vec/mod.rs/verified/raw_vec.rs "$TMP_DIR/raw_vec.rs"
  patch -f -N -F 0 "$TMP_DIR/raw_vec.rs" raw_vec_verified.patch > /dev/null
fi
