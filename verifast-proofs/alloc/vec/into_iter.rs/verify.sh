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

# Stage verified/ and verified_try_fold/ into STUB_DIR from canonical sources + zero-fuzz patches,
# avoiding checked-in multi-thousand-line duplicates of raw_vec.rs and verified_try_fold/into_iter.rs.
mkdir -p "$STUB_DIR/verified" "$STUB_DIR/verified_try_fold"
cp verified/lib.rs verified/into_iter.rs "$STUB_DIR/verified/"
cp ../../raw_vec/mod.rs/verified/raw_vec.rs "$STUB_DIR/verified/raw_vec.rs"
patch -f -N -F 0 "$STUB_DIR/verified/raw_vec.rs" raw_vec_verified.patch > /dev/null

cp verified/lib.rs "$STUB_DIR/verified/raw_vec.rs" "$STUB_DIR/verified_try_fold/"
cp verified/into_iter.rs "$STUB_DIR/verified_try_fold/into_iter.rs"
patch -f -N -F 0 "$STUB_DIR/verified_try_fold/into_iter.rs" try_fold.patch > /dev/null

# 1. Confirm untouched upstream original/into_iter.rs and staged verified_try_fold/into_iter.rs type-check cleanly
rustc +nightly-2026-09-25 --edition 2024 --crate-type lib --crate-name alloc \
  --extern safety="$STUB_DIR/libsafety.$DYLIB_EXT" -L dependency="$STUB_DIR" \
  --emit=metadata -o "$STUB_DIR/original.rmeta" original/lib.rs
rustc +nightly-2026-09-25 --edition 2024 --crate-type lib --crate-name alloc \
  --extern safety="$STUB_DIR/libsafety.$DYLIB_EXT" -L dependency="$STUB_DIR" \
  --emit=metadata -o "$STUB_DIR/verified_try_fold.rmeta" "$STUB_DIR/verified_try_fold/lib.rs"

# 2. Verify all IntoIter + bridged RawVec proofs (excl. try_fold) with VeriFast
verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
  -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/verified/lib.rs"

# 3. Verify refinement between with-directives/lib.rs and staged verified/lib.rs
refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs "$STUB_DIR/verified/lib.rs" > /dev/null

# 4. Verify IntoIter::try_fold (plus all verified methods) with VeriFast
verifast -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
  -extern_spec std=std_ext.rsspec \
  -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/verified_try_fold/lib.rs"

# 5. Mechanically enforce exact upstream correspondence and reviewed patch boundaries
if ! diff original/into_iter.rs ../../../../library/alloc/src/vec/into_iter.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
if ! diff original/raw_vec.rs ../../../../library/alloc/src/raw_vec/mod.rs; then
  echo "::error title=Please run verifast-proofs/patch-verifast-proofs.sh::Some VeriFast proofs are out of date; please chdir to verifast-proofs and run patch-verifast-proofs.sh to update them."
  false
fi
check_diff_matches_patch original/into_iter.rs with-directives/into_iter.rs \
  original/into_iter.rs with-directives/into_iter.rs with-directives.patch
