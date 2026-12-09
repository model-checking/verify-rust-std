#!/usr/bin/env bash
# Reproducibly build the patched VeriFast 26.10 toolchain (verifast, refinement-checker,
# vf-rust-mir-exporter, and stdlib .rsspec files) from pinned upstream commit f76012f
# plus the 3 auditable patch files in this directory.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

PATCH_DIR="$(cd "$(dirname "$0")" && pwd)"
OUT_DIR="${1:-${VF_OUT_DIR:-$HOME/.verifast/toolchains/verifast-26.10-ch18}}"
WORK_DIR="${VF_BUILD_WORK:-/tmp/vf-ch18-build}"
TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"

VF_COMMIT="f76012fb518703b1d98e243ac4f487f16877cfcb"
VF_RELEASE_URL="https://github.com/verifast/verifast/releases/download/26.10/verifast-26.10-linux.tar.gz"
VF_RELEASE_SHA256="5ad2a65997457fd5996a27f93107ef7e52c90c0d12b63b6e67f7acbc73e90efd"
VFDEPS_NAME="vfdeps-adf88dc"
VFDEPS_URL="https://github.com/verifast/vfdeps/releases/download/25.01/${VFDEPS_NAME}-linux.txz"
VFDEPS_SHA256="8d022c93d51a1d13ec1e782d767c60462405f6865d5ee416f82d6234e93ee580"

if [ -x "$OUT_DIR/bin/verifast" ] && [ -x "$OUT_DIR/bin/refinement-checker" ] && [ -x "$OUT_DIR/bin/vf-rust-mir-exporter" ]; then
  echo "Patched VeriFast already installed at $OUT_DIR"
  exit 0
fi

mkdir -p "$WORK_DIR" "$OUT_DIR"

# 1. Ensure Rust nightly-2026-09-25 with rustc-dev, llvm-tools-preview, rust-src
if ! rustup toolchain list | grep -q "$TOOLCHAIN"; then
  rustup toolchain install "$TOOLCHAIN" --component rust-src --component rustc-dev --component llvm-tools-preview
else
  rustup component add --toolchain "$TOOLCHAIN" rust-src rustc-dev llvm-tools-preview
fi

# 2. Download SHA256-verified official VeriFast 26.10 release (provides libz3.so & base bin/ runtime)
if [ ! -d "$WORK_DIR/verifast-26.10" ]; then
  echo "Downloading SHA256-verified VeriFast 26.10 release..."
  curl -fL "$VF_RELEASE_URL" -o "$WORK_DIR/verifast-26.10-linux.tar.gz"
  echo "$VF_RELEASE_SHA256  $WORK_DIR/verifast-26.10-linux.tar.gz" | sha256sum -c -
  tar -xzf "$WORK_DIR/verifast-26.10-linux.tar.gz" -C "$WORK_DIR"
fi

# 3. Download SHA256-verified official vfdeps (OCaml 5 + dune + capnp + z3 bindings)
VFDEPS="${VFDEPS_DIR:-$WORK_DIR/$VFDEPS_NAME}"
if [ ! -d "$VFDEPS" ]; then
  echo "Downloading SHA256-verified vfdeps ($VFDEPS_NAME)..."
  curl -fL "$VFDEPS_URL" -o "$WORK_DIR/${VFDEPS_NAME}-linux.txz"
  echo "$VFDEPS_SHA256  $WORK_DIR/${VFDEPS_NAME}-linux.txz" | sha256sum -c -
  tar -xf "$WORK_DIR/${VFDEPS_NAME}-linux.txz" -C "$WORK_DIR"
  # Ensure /tmp/vfdeps-adf88dc symlink exists (vfdeps binaries reference /tmp/vfdeps-adf88dc)
  if [ "$VFDEPS" != "/tmp/$VFDEPS_NAME" ] && [ ! -e "/tmp/$VFDEPS_NAME" ]; then
    ln -sfn "$VFDEPS" "/tmp/$VFDEPS_NAME"
  fi
fi

# 4. Install capnpc-ocaml-decoder (same tool used by verifast/verifast setup-build.sh)
DECODER_ROOT="$WORK_DIR/vf_decoder"
if [ ! -x "$DECODER_ROOT/bin/capnpc-ocaml-decoder" ]; then
  echo "Installing capnpc-ocaml-decoder..."
  cargo +"$TOOLCHAIN" install --locked --root "$DECODER_ROOT" --git https://github.com/btj/capnpc-ocaml-decoder
fi

# 5. Clone verifast at pinned commit f76012f and apply the 3 auditable patches
SRC_DIR="$WORK_DIR/verifast-src"
rm -rf "$SRC_DIR"
git init "$SRC_DIR"
git -C "$SRC_DIR" remote add origin https://github.com/verifast/verifast.git
git -C "$SRC_DIR" fetch --depth 1 origin "$VF_COMMIT"
git -C "$SRC_DIR" checkout FETCH_HEAD

echo "Applying 01-verifast-frontend-and-core.patch..."
git -C "$SRC_DIR" apply "$PATCH_DIR/01-verifast-frontend-and-core.patch"
echo "Applying 02-refinement-checker.patch..."
git -C "$SRC_DIR" apply "$PATCH_DIR/02-refinement-checker.patch"
echo "Applying 03-rust-stdlib-specs.patch..."
git -C "$SRC_DIR" apply "$PATCH_DIR/03-rust-stdlib-specs.patch"

# 6. Build patched vf-rust-mir-exporter (Rust MIR exporter with RawPtr pointee type & Unchecked BinOps)
echo "Building vf-rust-mir-exporter..."
export PATH="$DECODER_ROOT/bin:$VFDEPS/bin:$HOME/.cargo/bin:$PATH"
export LD_LIBRARY_PATH="$VFDEPS/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export LIBRARY_PATH="$VFDEPS/lib${LIBRARY_PATH:+:$LIBRARY_PATH}"
export OCAMLLIB="$VFDEPS/lib/ocaml"
export CAPNP_INCLUDE="$VFDEPS/include"
export CAPNP_INC_DIR="$VFDEPS/include"
export CAPNP="$VFDEPS/bin/capnp"

(cd "$SRC_DIR/src/rust_frontend/vf_mir_exporter" && cargo +"$TOOLCHAIN" build --release)

# 7. Build patched verifast and refinement-checker (OCaml via dune)
echo "Building verifast and refinement-checker..."
(cd "$SRC_DIR/src" && dune build -j "$(nproc)" vfconsole/vfconsole.exe refinement_checker/main.exe)

# 8. Assemble output directory from official 26.10 runtime + patched binaries + patched specs
cp -a "$WORK_DIR/verifast-26.10/bin" "$OUT_DIR/"
chmod -R u+w "$OUT_DIR/bin"
cp -f "$SRC_DIR/src/_build/default/vfconsole/vfconsole.exe" "$OUT_DIR/bin/verifast"
cp -f "$SRC_DIR/src/_build/default/refinement_checker/main.exe" "$OUT_DIR/bin/refinement-checker"
cp -f "$SRC_DIR/src/rust_frontend/vf_mir_exporter/target/release/vf_mir_exporter" "$OUT_DIR/bin/vf-rust-mir-exporter"
cp -f "$SRC_DIR/bin/rust/prelude.rsspec" "$OUT_DIR/bin/rust/prelude.rsspec"
cp -f "$SRC_DIR/bin/rust/prelude_core.rsspec" "$OUT_DIR/bin/rust/prelude_core.rsspec"
cp -f "$SRC_DIR/bin/rust/std/lib.rsspec" "$OUT_DIR/bin/rust/std/lib.rsspec"
chmod +x "$OUT_DIR/bin/verifast" "$OUT_DIR/bin/refinement-checker" "$OUT_DIR/bin/vf-rust-mir-exporter"

echo "Successfully built patched VeriFast 26.10 at $OUT_DIR"
