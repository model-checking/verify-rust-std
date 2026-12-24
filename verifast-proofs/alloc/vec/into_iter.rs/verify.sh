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

# Stage verified/ into STUB_DIR from canonical sources + zero-fuzz patch,
# avoiding a checked-in multi-thousand-line duplicate of raw_vec.rs.
mkdir -p "$STUB_DIR/verified"
cp verified/lib.rs verified/into_iter.rs "$STUB_DIR/verified/"
cp ../../raw_vec/mod.rs/verified/raw_vec.rs "$STUB_DIR/verified/raw_vec.rs"
patch -f -N -F 0 "$STUB_DIR/verified/raw_vec.rs" raw_vec_verified.patch > /dev/null

# 1. Confirm untouched upstream original/into_iter.rs type-checks cleanly
rustc +nightly-2026-09-25 --edition 2024 --crate-type lib --crate-name alloc \
  --extern safety="$STUB_DIR/libsafety.$DYLIB_EXT" -L dependency="$STUB_DIR" \
  --emit=metadata -o "$STUB_DIR/original.rmeta" original/lib.rs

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

# 2. Verify all IntoIter + bridged RawVec proofs with VeriFast (guarding against silent 0-statement pass)
run_verifast_checked 3500 -rustc_args "$RUSTC_ARGS" -extern_spec tuple_ext=tuple_ext.rsspec \
  -skip_specless_fns -ignore_unwind_paths -allow_assume "$STUB_DIR/verified/lib.rs"

# 3. Verify refinement between with-directives/lib.rs and staged verified/lib.rs
run_refcheck_checked --rustc-args "$RUSTC_ARGS" with-directives/lib.rs "$STUB_DIR/verified/lib.rs"

# 4. Mechanically enforce exact upstream correspondence and reviewed patch boundaries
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
