#!/usr/bin/env bash
# Reproducibly build the patched VeriFast 26.10 toolchain (verifast, refinement-checker,
# and vf-rust-mir-exporter) from pinned upstream commit f76012f plus the 5 auditable patch
# files in this directory. VeriFast's built-in bin/rust/ stdlib specs are left 100% stock.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

PATCH_DIR="$(cd "$(dirname "$0")" && pwd)"
OUT_DIR="${1:-${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch17}}"
WORK_DIR="${VF_BUILD_WORK:-/tmp/vf-ch17-build}"
TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
export RUSTUP_TOOLCHAIN="$TOOLCHAIN"

VF_COMMIT="f76012fb518703b1d98e243ac4f487f16877cfcb"
VF_RELEASE_URL="https://github.com/verifast/verifast/releases/download/26.10/verifast-26.10-linux.tar.gz"
VF_RELEASE_SHA256="5ad2a65997457fd5996a27f93107ef7e52c90c0d12b63b6e67f7acbc73e90efd"
VFDEPS_NAME="vfdeps-adf88dc"
VFDEPS_URL="https://github.com/verifast/vfdeps/releases/download/25.01/${VFDEPS_NAME}-linux.txz"
VFDEPS_SHA256="8d022c93d51a1d13ec1e782d767c60462405f6865d5ee416f82d6234e93ee580"
DECODER_REV="2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2"

PATCHES=(
  01-verifast-frontend-and-core.patch
  02-refinement-checker-upstream-fixes.patch
  03-rust-slice-ref-param-validity.patch
  04-rust-bool-bitwise-ops.patch
  05-rust-trait-impl-specs.patch
)
# Cache key only. This hash is computed here, at run time, over the concatenated patch files; a changed patch
# triggers a rebuild. No expected patch hash is stored in this script: the patches are fixed by the git commit
# that contains them. (The release tarball and vfdeps archive above are checked against stored SHA-256 values.)
PATCH_SHA="$(cd "$PATCH_DIR" && cat "${PATCHES[@]}" | sha256sum | awk '{print $1}')"

if [ -x "$OUT_DIR/bin/verifast" ] \
  && [ -x "$OUT_DIR/bin/refinement-checker" ] \
  && [ -x "$OUT_DIR/bin/vf-rust-mir-exporter" ] \
  && [ -f "$OUT_DIR/.patch-sha256" ] \
  && [ "$(cat "$OUT_DIR/.patch-sha256")" = "$PATCH_SHA" ]; then
  echo "Patched VeriFast (patch sha256 ${PATCH_SHA:0:12}) already installed at $OUT_DIR"
  exit 0
fi

mkdir -p "$WORK_DIR" "$OUT_DIR"

# 1. Ensure Rust nightly-2026-09-25 with rustc-dev, llvm-tools-preview, rust-src
if ! rustup toolchain list | grep -q "$TOOLCHAIN"; then
  rustup toolchain install "$TOOLCHAIN" --component rust-src --component rustc-dev --component llvm-tools-preview
else
  INSTALLED_COMPS="$(rustup component list --toolchain "$TOOLCHAIN" --installed)"
  for comp in rust-src rustc-dev llvm-tools; do
    if ! echo "$INSTALLED_COMPS" | grep -q "^$comp"; then
      rustup component add --toolchain "$TOOLCHAIN" "$comp"
    fi
  done
fi

# 2. Obtain SHA256-verified official VeriFast 26.10 release (provides libz3.so and stock bin/rust/)
STOCK_VF_DIR="$HOME/.verifast/toolchains/verifast-26.10"
if [ -d "$STOCK_VF_DIR/bin/rust" ] && [ -f "$STOCK_VF_DIR/bin/libz3.so" ]; then
  BASE_VF_DIR="$STOCK_VF_DIR"
else
  if [ ! -d "$WORK_DIR/verifast-26.10" ]; then
    echo "Downloading SHA256-verified VeriFast 26.10 release..."
    curl -fL "$VF_RELEASE_URL" -o "$WORK_DIR/verifast-26.10-linux.tar.gz"
    echo "$VF_RELEASE_SHA256  $WORK_DIR/verifast-26.10-linux.tar.gz" | sha256sum -c -
    tar -xzf "$WORK_DIR/verifast-26.10-linux.tar.gz" -C "$WORK_DIR"
  fi
  BASE_VF_DIR="$WORK_DIR/verifast-26.10"
fi

# 3. Download SHA256-verified official vfdeps (OCaml 5 + dune + capnp + z3 bindings)
VFDEPS="${VFDEPS_DIR:-$WORK_DIR/$VFDEPS_NAME}"
if [ ! -d "$VFDEPS" ]; then
  echo "Downloading SHA256-verified vfdeps ($VFDEPS_NAME)..."
  curl -fL "$VFDEPS_URL" -o "$WORK_DIR/${VFDEPS_NAME}-linux.txz"
  echo "$VFDEPS_SHA256  $WORK_DIR/${VFDEPS_NAME}-linux.txz" | sha256sum -c -
  tar -xf "$WORK_DIR/${VFDEPS_NAME}-linux.txz" -C "$WORK_DIR"
  if [ "$VFDEPS" != "/tmp/$VFDEPS_NAME" ] && [ ! -e "/tmp/$VFDEPS_NAME" ]; then
    ln -sfn "$VFDEPS" "/tmp/$VFDEPS_NAME"
  fi
fi

# 4. Install pinned capnpc-ocaml-decoder (same tool used by verifast/verifast setup-build.sh)
DECODER_ROOT="$WORK_DIR/vf_decoder"
if [ ! -x "$DECODER_ROOT/bin/capnpc-ocaml-decoder" ]; then
  echo "Installing capnpc-ocaml-decoder ($DECODER_REV)..."
  cargo +"$TOOLCHAIN" install --locked --root "$DECODER_ROOT" --git https://github.com/btj/capnpc-ocaml-decoder --rev "$DECODER_REV"
fi

# 5. Clone verifast at pinned commit f76012f and apply the 5 auditable patches
SRC_DIR="$WORK_DIR/verifast-src"
rm -rf "$SRC_DIR"
git init -q "$SRC_DIR"
git -C "$SRC_DIR" remote add origin https://github.com/verifast/verifast.git
git -C "$SRC_DIR" fetch --depth 1 origin "$VF_COMMIT"
git -C "$SRC_DIR" checkout -q FETCH_HEAD

for patch in "${PATCHES[@]}"; do
  echo "Applying $patch..."
  git -C "$SRC_DIR" apply "$PATCH_DIR/$patch"
done

# 6. Build patched vf-rust-mir-exporter
echo "Building vf-rust-mir-exporter..."
export PATH="$DECODER_ROOT/bin:$VFDEPS/bin:$HOME/.cargo/bin:$PATH"
export LD_LIBRARY_PATH="$VFDEPS/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export LIBRARY_PATH="$VFDEPS/lib${LIBRARY_PATH:+:$LIBRARY_PATH}"
export OCAMLLIB="$VFDEPS/lib/ocaml"
export OCAMLFIND_CONF="$VFDEPS/etc/findlib.conf"
export CAPNP_INCLUDE="$VFDEPS/include"
export CAPNP_INC_DIR="$VFDEPS/include"
export CAPNP="$VFDEPS/bin/capnp"

(cd "$SRC_DIR/src/rust_frontend/vf_mir_exporter" && cargo +"$TOOLCHAIN" build --release)

# 7. Build patched verifast and refinement-checker (OCaml via dune)
echo "Building verifast and refinement-checker..."
(cd "$SRC_DIR/src" && dune build -j "$(nproc)" vfconsole/vfconsole.exe refinement_checker/main.exe)

# 8. Assemble output directory from stock 26.10 runtime (unmodified bin/rust/) + patched binaries
rm -rf "$OUT_DIR/bin"
cp -a "$BASE_VF_DIR/bin" "$OUT_DIR/"
chmod -R u+w "$OUT_DIR/bin"
cp -f "$SRC_DIR/src/_build/default/vfconsole/vfconsole.exe" "$OUT_DIR/bin/verifast"
cp -f "$SRC_DIR/src/_build/default/refinement_checker/main.exe" "$OUT_DIR/bin/refinement-checker"
cp -f "$SRC_DIR/src/rust_frontend/vf_mir_exporter/target/release/vf_mir_exporter" "$OUT_DIR/bin/vf-rust-mir-exporter"
chmod +x "$OUT_DIR/bin/verifast" "$OUT_DIR/bin/refinement-checker" "$OUT_DIR/bin/vf-rust-mir-exporter"
echo "$PATCH_SHA" > "$OUT_DIR/.patch-sha256"

echo "Successfully built patched VeriFast 26.10 at $OUT_DIR (stock bin/rust/ untouched)"
