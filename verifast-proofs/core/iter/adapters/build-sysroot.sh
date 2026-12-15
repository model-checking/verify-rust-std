#!/usr/bin/env bash
# Build cached Rust sysroot artifacts needed to verify core::iter::adapters standalone
# with zero modifications to library/ or original/iter/adapters/:
#   - libsafety.so (no-op safety attribute proc-macro matching verify-rust-std)
#   - libcore_noenum.rlib (core from nightly-2026-09-25 rust-src without duplicate
#     #[rustc_diagnostic_item = "Enumerate"])
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"

TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
export RUSTUP_TOOLCHAIN="$TOOLCHAIN"
RUSTC="$(rustup which --toolchain "$TOOLCHAIN" rustc)"
HOST_TRIPLE="$("$RUSTC" -vV | sed -n 's/^host: //p')"
SYSROOT_DIR="${VF_SYSROOT_DIR:-$REPO_ROOT/library/target/vf_sysroot_iter_adapters}"
LIB_DIR="$SYSROOT_DIR/lib/rustlib/$HOST_TRIPLE/lib"

if [ -f "$LIB_DIR/libcore_noenum.rlib" ] && [ -f "$LIB_DIR/libsafety.so" ]; then
  echo "Sysroot already built at $LIB_DIR"
  exit 0
fi

RUST_SYSROOT="$("$RUSTC" --print sysroot)"
RUST_SRC="$RUST_SYSROOT/lib/rustlib/src/rust/library"
if [ ! -d "$RUST_SRC/core" ]; then
  echo "Installing rust-src component for $TOOLCHAIN..."
  rustup component add --toolchain "$TOOLCHAIN" rust-src
fi

mkdir -p "$LIB_DIR"
cp -rn "$RUST_SYSROOT/lib/rustlib/$HOST_TRIPLE/lib/"* "$LIB_DIR/" 2>/dev/null || true

TMPWORK="$(mktemp -d)"
trap 'rm -rf "$TMPWORK"' EXIT

echo "Building libsafety.so..."
"$RUSTC" --edition=2024 --crate-type=proc-macro --crate-name safety \
  "$SCRIPT_DIR/original/safety.rs" \
  -o "$LIB_DIR/libsafety.so"

echo "Building libcore_noenum.rlib from $RUST_SRC/core..."
cp -r "$RUST_SRC/core" "$TMPWORK/core"
ln -s "$RUST_SRC/stdarch" "$TMPWORK/stdarch"
ln -s "$RUST_SRC/portable-simd" "$TMPWORK/portable-simd"

python3 - "$TMPWORK/core/src/iter/adapters/enumerate.rs" <<'PY'
import sys
p = sys.argv[1]
s = open(p).read()
needle = '#[rustc_diagnostic_item = "Enumerate"]\n'
assert s.count(needle) == 1, f"Expected unique Enumerate diagnostic item in {p}"
open(p, "w").write(s.replace(needle, "", 1))
PY

"$RUSTC" --crate-name core --crate-type lib --edition=2024 \
  "$TMPWORK/core/src/lib.rs" \
  -C opt-level=0 -C debuginfo=0 \
  -Z force-unstable-if-unmarked \
  -A warnings \
  -o "$LIB_DIR/libcore_noenum.rlib"

echo "Successfully built Ch16 sysroot at $LIB_DIR"
