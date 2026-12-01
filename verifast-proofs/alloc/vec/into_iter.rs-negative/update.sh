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
  # Regenerate each mutant directly from the already-updated positive verified/into_iter.rs
  # plus its exact 1-line UB mutation patch (avoiding stale symlink merge bases).
  cp ../into_iter.rs/verified/into_iter.rs mutant1_zst_next_back_read_end/into_iter.rs
  patch -p0 --batch --forward --fuzz=0 mutant1_zst_next_back_read_end/into_iter.rs mutant1.patch
  rm -f mutant1_zst_next_back_read_end/into_iter.rs.orig

  cp ../into_iter.rs/verified/into_iter.rs mutant2_fold_skip_ptr_advance/into_iter.rs
  patch -p0 --batch --forward --fuzz=0 mutant2_fold_skip_ptr_advance/into_iter.rs mutant2.patch
  rm -f mutant2_fold_skip_ptr_advance/into_iter.rs.orig

  write_expected_diff verified/into_iter.rs mutant1_zst_next_back_read_end/into_iter.rs \
    ../into_iter.rs/verified/into_iter.rs mutant1_zst_next_back_read_end/into_iter.rs mutant1.patch
  write_expected_diff verified/into_iter.rs mutant2_fold_skip_ptr_advance/into_iter.rs \
    ../into_iter.rs/verified/into_iter.rs mutant2_fold_skip_ptr_advance/into_iter.rs mutant2.patch
fi
