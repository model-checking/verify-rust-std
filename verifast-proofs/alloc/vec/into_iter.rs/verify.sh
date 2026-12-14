
#!/usr/bin/env bash
# Assemble and run the stock CH24 integration profile in a disposable directory.
set -euo pipefail

suite=$(cd -- "$(dirname -- "$0")" && pwd)
root=$(cd -- "$suite/../../../.." && pwd)
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT

cp -R -- "$suite/original" "$stage/original"
cp -R -- "$stage/original" "$stage/with-directives"
cp -R -- "$suite/with-directives/." "$stage/with-directives/"
cp -R -- "$stage/with-directives" "$stage/verified"
cp -R -- "$suite/verified/." "$stage/verified/"
cp -- "$suite/alloc-intrinsics.rsspec" "$stage/"
(cd -- "$stage" && sha256sum --check --quiet "$suite/STOCK_STAGE.sha256")

if [[ ${1:-} == --stage-only ]]; then
    echo "Stock stage byte checks passed; no solver invoked"
    exit 0
fi
if (( $# != 0 )); then
    printf 'Usage: %s [--stage-only]\n' "$0" >&2
    exit 2
fi

export VFVERSION=26.10
export VFPLATFORM=linux
export LIBRARY="$root/library/alloc/src"
export RUSTUP_TOOLCHAIN=nightly-2026-09-25
export LC_ALL=C
export VFTOOLCHAINS=${VFTOOLCHAINS:-$HOME/.verifast/toolchains}
export VERIFAST_HOME="$VFTOOLCHAINS/verifast-$VFVERSION"
# Use the repository's existing stock release installer and tarball SHA-256 pin.
. "$root/verifast-proofs/setup-verifast-home"
set +x
rustup component add --toolchain "$RUSTUP_TOOLCHAIN" rustc-dev rust-src llvm-tools-preview
bash "$suite/replay-stock.sh" "$stage" all
