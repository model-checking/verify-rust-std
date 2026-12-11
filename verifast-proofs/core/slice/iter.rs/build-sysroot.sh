#!/usr/bin/env bash
# Build the Rust sysroot artifacts needed to verify core::slice::iter standalone:
#   - libsafety.so (no-op safety attribute proc-macro matching verify-rust-std)
#   - libcore_noiter.rlib (core crate from nightly-2026-09-25 rust-src with ub_checks::Invariant stub)
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../.." && pwd)"

TOOLCHAIN="${VF_RUST_TOOLCHAIN:-nightly-2026-09-25}"
export RUSTUP_TOOLCHAIN="$TOOLCHAIN"
RUSTC="$(rustup which --toolchain "$TOOLCHAIN" rustc)"
HOST_TRIPLE="$("$RUSTC" -vV | sed -n 's/^host: //p')"
SYSROOT_DIR="${VF_SYSROOT_DIR:-$REPO_ROOT/library/target/vf_sysroot_iter}"
LIB_DIR="$SYSROOT_DIR/lib/rustlib/$HOST_TRIPLE/lib"

if [ -f "$LIB_DIR/libcore_noiter.rlib" ] && [ -f "$LIB_DIR/libsafety.so" ]; then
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
# Copy toolchain host libraries so rustc can resolve proc_macro and friends.
cp -rn "$RUST_SYSROOT/lib/rustlib/$HOST_TRIPLE/lib/"* "$LIB_DIR/" 2>/dev/null || true

TMPWORK="$(mktemp -d)"
trap 'rm -rf "$TMPWORK"' EXIT

echo "Building libsafety.so..."
"$RUSTC" --edition=2021 --crate-type proc-macro --crate-name safety \
  "$SCRIPT_DIR/safety-stub/safety.rs" \
  -o "$LIB_DIR/libsafety.so"

echo "Building libcore_noiter.rlib from $RUST_SRC/core..."
cp -r "$RUST_SRC/core" "$TMPWORK/core"
ln -s "$RUST_SRC/stdarch" "$TMPWORK/stdarch"
ln -s "$RUST_SRC/portable-simd" "$TMPWORK/portable-simd"

# Add verify-rust-std's ub_checks::{Invariant, same_allocation, can_dereference, can_write}
# stub so core::slice::iter's `use crate::ub_checks::Invariant;` resolves cleanly.
cat >> "$TMPWORK/core/src/ub_checks.rs" <<'EOF'

#[unstable(feature = "ub_checks", issue = "none")]
pub trait Invariant {
    fn is_safe(&self) -> bool { true }
}
#[unstable(feature = "ub_checks", issue = "none")]
impl<T: ?Sized> Invariant for &T {}
#[unstable(feature = "ub_checks", issue = "none")]
impl<T: ?Sized> Invariant for &mut T {}
#[unstable(feature = "ub_checks", issue = "none")]
pub fn same_allocation<T: ?Sized>(_a: *const T, _b: *const T) -> bool { true }
#[unstable(feature = "ub_checks", issue = "none")]
pub fn can_dereference<T: ?Sized>(_p: *const T) -> bool { true }
#[unstable(feature = "ub_checks", issue = "none")]
pub fn can_write<T: ?Sized>(_p: *mut T) -> bool { true }
EOF

# Make [T]::iter and [T]::iter_mut pub(crate) and strip the SliceIter diagnostic item
# in the temporary core build so original/lib.rs and verified/lib.rs compile cleanly
# against core without duplicate inherent methods or duplicate diagnostic items.
python3 - "$TMPWORK/core/src/slice/mod.rs" "$TMPWORK/core/src/slice/iter.rs" <<'PY'
import sys
p_mod, p_iter = sys.argv[1], sys.argv[2]
s = open(p_mod).read()
for old, new in [
    ("    pub const fn iter(&self) -> Iter<'_, T> {", "    pub(crate) const fn iter(&self) -> Iter<'_, T> {"),
    ("    pub const fn iter_mut(&mut self) -> IterMut<'_, T> {", "    pub(crate) const fn iter_mut(&mut self) -> IterMut<'_, T> {"),
]:
    assert s.count(old) == 1, f"Expected unique match for {old}"
    s = s.replace(old, new, 1)
open(p_mod, "w").write(s)

si = open(p_iter).read()
diag = '#[rustc_diagnostic_item = "SliceIter"]\n'
assert si.count(diag) == 1, "Expected SliceIter diagnostic item"
open(p_iter, "w").write(si.replace(diag, "", 1))
PY

"$RUSTC" \
  --crate-name core \
  --crate-type rlib \
  --edition=2024 \
  -C opt-level=0 \
  --cap-lints=allow \
  -Z force-unstable-if-unmarked \
  -Z unstable-options \
  --cfg 'ub_checks' \
  "$TMPWORK/core/src/lib.rs" \
  -o "$LIB_DIR/libcore_noiter.rlib"

echo "Built sysroot successfully at $LIB_DIR"
