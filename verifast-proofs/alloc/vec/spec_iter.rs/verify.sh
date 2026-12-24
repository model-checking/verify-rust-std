set -e -x

export VFVERSION=26.10

# Ensure VeriFast toolchain and matching nightly rustc (nightly-2026-09-25) are available
. "$(dirname "$0")/../../../setup-verifast-home"

if [[ "$(uname)" == "Darwin" ]]; then
  DYLIB_EXT="dylib"
else
  DYLIB_EXT="so"
fi

STUB_DIR="$(mktemp -d)"
trap 'rm -rf "$STUB_DIR"' EXIT

check_diff_matches_patch() {
  local label_a="$1"
  local label_b="$2"
  local file_a="$3"
  local file_b="$4"
  local patch_file="$5"
  local patched="$STUB_DIR/$(basename "$patch_file").patched"
  if cmp -s "$file_a" "$file_b"; then
    echo "ERROR: expected $file_a and $file_b to differ via $patch_file, but they are identical" >&2
    exit 1
  fi
  cp "$file_a" "$patched"
  patch -f -N -F 0 "$patched" "$patch_file" > /dev/null
  diff -u --label "$label_a+$patch_file" --label "$label_b" "$patched" "$file_b"
}

rustc +nightly-2026-09-25 --edition 2024 --crate-type proc-macro --crate-name safety \
  -o "$STUB_DIR/libsafety.$DYLIB_EXT" safety_stub.rs

RUSTC_ARGS="--edition 2024 --crate-name alloc --extern safety=$STUB_DIR/libsafety.$DYLIB_EXT -L dependency=$STUB_DIR"

# Stage original/, with-directives/, and verified/ into STUB_DIR from canonical sources + zero-fuzz patches,
# avoiding checked-in multi-thousand-line duplicates of raw_vec.rs and into_iter.rs.
mkdir -p "$STUB_DIR/original" "$STUB_DIR/with-directives" "$STUB_DIR/verified"

cp original/lib.rs original/spec_extend.rs original/spec_from_iter.rs original/spec_from_iter_nested.rs "$STUB_DIR/original/"
cp ../into_iter.rs/original/into_iter.rs "$STUB_DIR/original/into_iter.rs"
cp ../../raw_vec/mod.rs/original/raw_vec.rs "$STUB_DIR/original/raw_vec.rs"

cp with-directives/lib.rs with-directives/spec_extend.rs with-directives/spec_from_iter.rs with-directives/spec_from_iter_nested.rs "$STUB_DIR/with-directives/"
cp ../into_iter.rs/with-directives/into_iter.rs "$STUB_DIR/with-directives/into_iter.rs"
cp ../../raw_vec/mod.rs/with-directives/raw_vec.rs "$STUB_DIR/with-directives/raw_vec.rs"
patch -f -N -F 0 "$STUB_DIR/with-directives/raw_vec.rs" raw_vec_with_directives.patch > /dev/null

cp verified/lib.rs verified/spec_extend.rs verified/spec_from_iter.rs verified/spec_from_iter_nested.rs "$STUB_DIR/verified/"
cp ../into_iter.rs/verified/into_iter.rs "$STUB_DIR/verified/into_iter.rs"
cp ../../raw_vec/mod.rs/verified/raw_vec.rs "$STUB_DIR/verified/raw_vec.rs"
patch -f -N -F 0 "$STUB_DIR/verified/raw_vec.rs" ../into_iter.rs/raw_vec_verified.patch > /dev/null
patch -f -N -F 0 "$STUB_DIR/verified/raw_vec.rs" raw_vec_reserve.patch > /dev/null

# 1. Confirm untouched upstream original/ and staged verified/ type-check cleanly
rustc +nightly-2026-09-25 --edition 2024 --crate-type lib --crate-name alloc \
  --extern safety="$STUB_DIR/libsafety.$DYLIB_EXT" -L dependency="$STUB_DIR" \
  --emit=metadata -o "$STUB_DIR/original.rmeta" "$STUB_DIR/original/lib.rs"
rustc +nightly-2026-09-25 --edition 2024 --crate-type lib --crate-name alloc \
  --extern safety="$STUB_DIR/libsafety.$DYLIB_EXT" -L dependency="$STUB_DIR" \
  --emit=metadata -o "$STUB_DIR/verified.rmeta" "$STUB_DIR/verified/lib.rs"

run_verifast_checked() {
  local min_stmts="$1"
  shift
  local vf_log="$STUB_DIR/verifast_pos.log"
  local rc=0
  verifast "$@" > "$vf_log" 2>&1 || rc=$?
  cat "$vf_log"
  if [[ "$rc" -ne 0 ]]; then
    exit "$rc"
  fi
  local stmts
  stmts="$(sed -n 's/.*0 errors found (\([0-9][0-9]*\) statements verified).*/\1/p' "$vf_log" | tail -n 1)"
  if [[ -z "$stmts" || "$stmts" -lt "$min_stmts" ]]; then
    echo "ERROR: VeriFast verified '${stmts:-0}' statements (expected >= $min_stmts)" >&2
    exit 1
  fi
}

run_refcheck_checked() {
  local rc_log="$STUB_DIR/refcheck.log"
  local rc=0
  refinement-checker "$@" > "$rc_log" 2>&1 || rc=$?
  if [[ "$rc" -ne 0 ]]; then
    cat "$rc_log" >&2
    exit "$rc"
  fi
  if ! grep -qF "No refinement errors found" "$rc_log"; then
    cat "$rc_log" >&2
    echo "ERROR: refinement-checker exited 0 without 'No refinement errors found'" >&2
    exit 1
  fi
}

# 2. Verify SpecFromIterNested, SpecFromIter, SpecExtend, Vec::extend_desugared/reserve, IntoIter, and RawVec with VeriFast
run_verifast_checked 4500 -rustc_args "$RUSTC_ARGS" \
  -extern_spec tuple_ext=tuple_ext.rsspec \
  -extern_spec std=std_ext.rsspec \
  -extern_spec trivial_clone_ext=trivial_clone_ext.rsspec \
  -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/verified/lib.rs"

# 3. Verify MIR refinement between staged with-directives/lib.rs and staged verified/lib.rs
run_refcheck_checked --rustc-args "$RUSTC_ARGS" "$STUB_DIR/with-directives/lib.rs" "$STUB_DIR/verified/lib.rs"

# 3b. Verify MIR refinement (--ignore-directives) between original and with-directives for all 3 spec_*.rs modules
#     (sharing with-directives/{into_iter,raw_vec}.rs because those have disclosed non-directive patches)
mkdir -p "$STUB_DIR/orig_spec_only"
cp original/lib.rs original/spec_extend.rs original/spec_from_iter.rs original/spec_from_iter_nested.rs "$STUB_DIR/orig_spec_only/"
cp "$STUB_DIR/with-directives/into_iter.rs" "$STUB_DIR/with-directives/raw_vec.rs" "$STUB_DIR/orig_spec_only/"
run_refcheck_checked --ignore-directives --rustc-args "$RUSTC_ARGS" "$STUB_DIR/orig_spec_only/lib.rs" "$STUB_DIR/with-directives/lib.rs"

# 4. Mechanically enforce exact upstream correspondence and reviewed patch boundaries
extract_vec_method() {
  local file="$1"
  local sig="$2"
  awk -v sig="$sig" '
    index($0, sig) > 0 { found = 1 }
    found { print; if ($0 == "    }") { exit 0 } }
    END { if (!found) exit 1 }
  ' "$file"
}
for sig in \
  "    pub const fn new() -> Self {" \
  "    pub const fn new_in(alloc: A) -> Self {" \
  "    pub fn with_capacity_in(capacity: usize, alloc: A) -> Self {" \
  "    pub const fn capacity(&self) -> usize {" \
  "    pub fn reserve(&mut self, additional: usize) {" \
  "    unsafe fn append_elements(&mut self, other: *const [T]) {" \
  "    unsafe fn append_elements_unreserved(&mut self, other: *const [T]) {" \
  "    fn extend_desugared<I: Iterator<Item = T>>(&mut self, mut iterator: I) {"; do
  extract_vec_method original/lib.rs "$sig" > "$STUB_DIR/orig_fn.rs"
  extract_vec_method ../../../../library/alloc/src/vec/mod.rs "$sig" > "$STUB_DIR/upstream_fn.rs"
  if ! diff -u --label "original/lib.rs ($sig)" --label "library/alloc/src/vec/mod.rs ($sig)" "$STUB_DIR/orig_fn.rs" "$STUB_DIR/upstream_fn.rs"; then
    echo "::error title=spec_iter original/lib.rs Vec method out of date::Method $sig in spec_iter.rs/original/lib.rs differs from library/alloc/src/vec/mod.rs"
    false
  fi
done
for f in spec_extend.rs spec_from_iter.rs spec_from_iter_nested.rs; do
  if ! diff "original/$f" "../../../../library/alloc/src/vec/$f"; then
    echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
    false
  fi
done
if ! diff ../into_iter.rs/original/into_iter.rs ../../../../library/alloc/src/vec/into_iter.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
if ! diff ../../raw_vec/mod.rs/original/raw_vec.rs ../../../../library/alloc/src/raw_vec/mod.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
check_diff_matches_patch original/spec_extend.rs with-directives/spec_extend.rs \
  original/spec_extend.rs with-directives/spec_extend.rs with-directives-spec_extend.patch
check_diff_matches_patch original/spec_from_iter.rs with-directives/spec_from_iter.rs \
  original/spec_from_iter.rs with-directives/spec_from_iter.rs with-directives-spec_from_iter.patch
diff -u original/spec_from_iter_nested.rs with-directives/spec_from_iter_nested.rs
