#!/bin/sh
# Build the reviewed source tag plus the enclosed verifier repairs on Linux.
# This recipe is prepared for CI; it has not been executed on this macOS host.
set -eu
test "$(uname -s)" = Linux
proof_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cache=${1:?pass an absolute writable build-cache directory}
case "$cache" in /*) ;; *) echo 'Build cache must be absolute.' >&2; exit 1;; esac
mkdir -p "$cache"
build_hash=$(cat "$proof_dir/verifast-core.patch" "$proof_dir/build-linux-tools.sh" | shasum -a 256 | cut -d ' ' -f 1)
source_dir="$cache/verifast-26.10"
if test -f "$cache/complete-$build_hash" && test -x "$source_dir/bin/verifast-atomic" && test -x "$source_dir/bin/refinement-checker-atomic"; then
    exit 0
fi
if test -e "$source_dir"; then
    echo 'An incomplete or different tool build exists. Use a fresh cache directory.' >&2
    exit 1
fi
curl --fail --location --retry 3 --proto '=https' --tlsv1.2 \
    https://codeload.github.com/verifast/verifast/tar.gz/refs/tags/26.10 \
    --output "$cache/verifast-source.tar.gz"
echo "d8ac9f2f744216460c440560e2b23de81d57fcdf5384689e4983adca0fadc37a  $cache/verifast-source.tar.gz" | shasum -a 256 -c
tar -xf "$cache/verifast-source.tar.gz" -C "$cache"
patch --batch -p1 -d "$source_dir" < "$proof_dir/verifast-core.patch"

# These upstream OCaml dependencies contain paths relative to /tmp.
if ! test -d /tmp/vfdeps-adf88dc; then
    curl --fail --location --retry 3 --proto '=https' --tlsv1.2 \
        https://github.com/verifast/vfdeps/releases/download/25.01/vfdeps-adf88dc-linux.txz \
        --output "$cache/vfdeps.txz"
    echo "8d022c93d51a1d13ec1e782d767c60462405f6865d5ee416f82d6234e93ee580  $cache/vfdeps.txz" | shasum -a 256 -c
    tar -xf "$cache/vfdeps.txz" -C /tmp
fi
export PATH="/tmp/vfdeps-adf88dc/bin:$PATH"
export CAPNP_INC_DIR=/tmp/vfdeps-adf88dc/include
export LD_LIBRARY_PATH="/tmp/vfdeps-adf88dc/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
rustup toolchain install nightly-2026-09-25 --profile minimal --component rustc-dev --component llvm-tools-preview
# Default x86-64 Rust configurations omit 128-bit atomics. The proof target
# must expose every width required by the challenge. No target binary runs.
rustup target add --toolchain nightly-2026-09-25 aarch64-unknown-linux-gnu

# The small upstream schema generator is enclosed at a fixed content hash.
echo "954953a3e89f1960809491e52be93af1750f01f23aac13d6225a596843235851  $proof_dir/tool-inputs/capnpc-decoder.tar.gz" | shasum -a 256 -c
tar -xf "$proof_dir/tool-inputs/capnpc-decoder.tar.gz" -C "$cache"
cargo +nightly-2026-09-25 build --locked --release --manifest-path "$cache/capnpc-ocaml-decoder-main/Cargo.toml"
export PATH="$cache/capnpc-ocaml-decoder-main/target/release:$PATH"

# Current rustc adds style lints to the upstream Cap'n Proto source.
# Capping lints does not suppress compiler errors or verification obligations.
export RUSTFLAGS='--cap-lints warn'
make -C "$source_dir/src" WITHOUT_LABLGTK=yes verifast ../bin/refinement-checker build-vf-rust-mir-exporter
cat > "$source_dir/bin/rustc-atomic" <<'EOF'
#!/bin/sh
exec rustup run nightly-2026-09-25 rustc --target aarch64-unknown-linux-gnu "$@"
EOF
cat > "$source_dir/bin/verifast-atomic" <<'EOF'
#!/bin/sh
bin=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec "$bin/verifast" -rustc_args '--target aarch64-unknown-linux-gnu' "$@"
EOF
cat > "$source_dir/bin/refinement-checker-atomic" <<'EOF'
#!/bin/sh
bin=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec "$bin/refinement-checker" --rustc-args '--target aarch64-unknown-linux-gnu' "$@"
EOF
chmod +x "$source_dir/bin/rustc-atomic" "$source_dir/bin/verifast-atomic" "$source_dir/bin/refinement-checker-atomic"
touch "$cache/complete-$build_hash"
