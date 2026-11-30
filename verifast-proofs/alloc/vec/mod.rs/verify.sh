set -e -x

export VFVERSION=26.10

# Ensure VeriFast toolchain is available; also ensure pinned rustc (nightly-2026-09-25)
# is installed even when $VERIFAST_HOME was restored from a cache.
. ../../../setup-verifast-home
if ! rustup toolchain list | grep -q '^nightly-2026-09-25'; then
  rustup toolchain install nightly-2026-09-25
fi

STAGE="$(mktemp -d)"
trap 'rm -rf "$STAGE"' EXIT

if [[ "$(uname)" == "Darwin" ]]; then
  SO_EXT="dylib"
else
  SO_EXT="so"
fi

rustc +nightly-2026-09-25 --edition 2021 --crate-type proc-macro --crate-name safety \
  -o "$STAGE/libsafety.$SO_EXT" safety_stub.rs

ALLOC_SRC="../../../../library/alloc/src"
VF_ORIG="$VERIFAST_HOME/tests/rust/safe_abstraction/vec/original"

stage_tree() {
  local dst="$1"
  mkdir -p "$dst/boxed" "$dst/collections/vec_deque" "$dst/raw_vec" "$dst/vec"
  cp lib.rs "$dst/lib.rs"
  for f in alloc.rs borrow.rs boxed.rs fmt.rs intrinsics.rs macros.rs panicking.rs slice.rs str.rs string.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$VF_ORIG/$f" > "$dst/$f"
  done
  for f in "$VF_ORIG/boxed/"*.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$f" > "$dst/boxed/$(basename "$f")"
  done
  sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$VF_ORIG/collections/mod.rs" > "$dst/collections/mod.rs"
  for f in "$VF_ORIG/collections/vec_deque/"*.rs; do
    sed 's/CURRENT_RUSTC_VERSION/1.100.0/g' "$f" > "$dst/collections/vec_deque/$(basename "$f")"
  done
  cp "$ALLOC_SRC/raw_vec/mod.rs" "$dst/raw_vec/mod.rs"
  for f in "$ALLOC_SRC/vec/"*.rs; do
    base="$(basename "$f")"
    case "$base" in
      verify*.rs) ;;
      *) cp "$f" "$dst/vec/$base" ;;
    esac
  done
}

stage_tree "$STAGE/original"
cp original/vec_mod.rs "$STAGE/original/vec/mod.rs"
cp original/spec_extend_with.rs "$STAGE/original/vec/spec_extend_with.rs"
cp original/set_len_on_drop.rs "$STAGE/original/vec/set_len_on_drop.rs"

cp -a "$STAGE/original" "$STAGE/with-directives"
cp ../../raw_vec/mod.rs/with-directives/raw_vec.rs "$STAGE/with-directives/raw_vec/mod.rs"
cp with-directives/spec_extend_with.rs "$STAGE/with-directives/vec/spec_extend_with.rs"

cp -a "$STAGE/with-directives" "$STAGE/verified"
cp verified/raw_vec_mod.rs "$STAGE/verified/raw_vec/mod.rs"
cp verified/vec_mod.rs "$STAGE/verified/vec/mod.rs"
cp verified/spec_extend_with.rs "$STAGE/verified/vec/spec_extend_with.rs"
cp verified/set_len_on_drop.rs "$STAGE/verified/vec/set_len_on_drop.rs"

RUSTC_ARGS="--crate-name alloc --edition 2024 --extern safety=$STAGE/libsafety.$SO_EXT"

verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -ignore_unwind_paths -allow_assume "$STAGE/verified/lib.rs"
refinement-checker --ignore-directives --rustc-args "$RUSTC_ARGS" "$STAGE/original/lib.rs" "$STAGE/with-directives/lib.rs" > /dev/null
refinement-checker --rustc-args "$RUSTC_ARGS" "$STAGE/with-directives/lib.rs" "$STAGE/verified/lib.rs" > /dev/null

if ! diff original/vec_mod.rs "$ALLOC_SRC/vec/mod.rs"; then
  echo "::error title=VeriFast proof out of date::original/vec_mod.rs differs from library/alloc/src/vec/mod.rs"
  false
fi
if ! diff original/spec_extend_with.rs "$ALLOC_SRC/vec/spec_extend_with.rs"; then
  echo "::error title=VeriFast proof out of date::original/spec_extend_with.rs differs from library/alloc/src/vec/spec_extend_with.rs"
  false
fi
if ! diff original/set_len_on_drop.rs "$ALLOC_SRC/vec/set_len_on_drop.rs"; then
  echo "::error title=VeriFast proof out of date::original/set_len_on_drop.rs differs from library/alloc/src/vec/set_len_on_drop.rs"
  false
fi
python3 sync_raw_vec.py --check
