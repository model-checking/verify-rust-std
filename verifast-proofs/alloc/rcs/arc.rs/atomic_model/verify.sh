#!/bin/bash
set -e -x

cd "$(dirname "$0")"

export VFVERSION=26.10
. ../../../../setup-verifast-home

RUSTC_CMD="${RUSTC:-rustc +nightly-2026-09-25}"

BUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/arc_atomic_model.XXXXXX")"
trap 'rm -rf "$BUILD_DIR"' EXIT

# Build the zero-overhead re-export crates into a temp dir (never into the working tree)
$RUSTC_CMD --edition 2024 --crate-type=lib --crate-name=arc_atomic arc_atomic.rs -o "$BUILD_DIR/libarc_atomic.rlib"
$RUSTC_CMD --edition 2024 --crate-type=lib --crate-name=arc_atomic_cas arc_atomic_cas.rs -o "$BUILD_DIR/libarc_atomic_cas.rlib"

# Verify standalone Arc + Weak concurrent proof (new, deref, clone, drop,
# downgrade, upgrade, is_unique/get_mut, try_unwrap, strong_count, weak_count,
# Weak::new, Weak::clone, Weak::drop) under real Relaxed/Acquire/Release + fence(Acquire).
../../../../verifast \
  -rustc_args "--edition 2024 --extern arc_atomic_cas=$BUILD_DIR/libarc_atomic_cas.rlib" \
  -extern_spec "arc_atomic_cas=$PWD/arc_atomic_cas.rsspec" \
  -ignore_unwind_paths -ignore_ref_creation -allow_assume \
  arc_weak_test.rs
