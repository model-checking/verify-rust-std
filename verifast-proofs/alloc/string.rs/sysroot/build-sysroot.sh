#!/bin/bash
# Builds the sysroot that the Challenge 10 proof is compiled against (README.md, "The sysroot").
#
#   bash build-sysroot.sh DIRECTORY
#
# DIRECTORY/lib/rustlib/<target>/lib then holds libcore.rlib, libcompiler_builtins.rlib and liballoc.rlib, built from the
# rust-src component of the toolchain TOOLCHAIN with rust-src-2026-09-25.patch applied. Their sources stay in
# DIRECTORY/src, because VeriFast reads them. Only type checking and metadata matter: nothing is linked or run.
#
# Why: string.rs defines `String`, and the stock alloc also defines it, as a lang item. Our alloc is the stock one without
# that lang item and its diagnostic items, so that the proof crate's `String` is the only one. The other edits are small
# back-ports and visibility changes, listed in the patch and in README.md.
set -euo pipefail

TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}
here=$(cd "$(dirname "$0")" && pwd)
[ $# = 1 ] || { echo "usage: build-sysroot.sh DIRECTORY" >&2; exit 2; }
mkdir -p "$1"
out=$(cd "$1" && pwd)
die() { echo "::error::$*" >&2; exit 1; }

rustc() { rustup run "$TOOLCHAIN" rustc "$@"; }
host=$(rustc -vV | sed -n 's/^host: //p')
[ -n "$host" ] || die "rustc of $TOOLCHAIN does not name its host"
# VFTARGET, if set, is the target to build for (as ../verify.sh passes it to VeriFast). Nothing is linked, so no other
# component of the toolchain is needed for it.
target=${VFTARGET:-$host}
library=$(rustc --print sysroot)/lib/rustlib/src/rust/library
[ -f "$library/core/src/lib.rs" ] || die "no rust-src in $TOOLCHAIN (rustup component add rust-src --toolchain $TOOLCHAIN)"

[ ! -e "$out/src" ] || die "$out/src exists already. Remove $out and try again."
mkdir -p "$out/src" "$out/lib/rustlib/$target/lib"
cp -R "$library/core" "$library/alloc" "$out/src/"
# core includes files of these two by relative path.
ln -s "$library/portable-simd" "$out/src/portable-simd"
ln -s "$library/stdarch" "$out/src/stdarch"
mkdir "$out/src/compiler_builtins"
cp "$here/compiler_builtins/lib.rs" "$out/src/compiler_builtins/lib.rs"
patch -s -d "$out/src" -p1 < "$here/rust-src-2026-09-25.patch" || die "rust-src-2026-09-25.patch does not apply to the rust-src of $TOOLCHAIN"

lib=$out/lib/rustlib/$target/lib
flags=(--edition=2024 --crate-type lib --target "$target" -C embed-bitcode=no -Z force-unstable-if-unmarked -A warnings)
rustc --crate-name core "${flags[@]}" "$out/src/core/src/lib.rs" -o "$lib/libcore.rlib"
rustc --crate-name compiler_builtins "${flags[@]}" --sysroot "$out" "$out/src/compiler_builtins/lib.rs" -o "$lib/libcompiler_builtins.rlib"
rustc --crate-name alloc "${flags[@]}" --sysroot "$out" "$out/src/alloc/src/lib.rs" -o "$lib/liballoc.rlib"
echo "== Built the sysroot $out for $target"
