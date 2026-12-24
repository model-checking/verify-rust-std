#!/usr/bin/env bash
# Print the tool directory on stdout. Build messages go to stderr.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tc=nightly-2026-11-21
base=5b7d6f529e673f0f59aa9c11d7e95a70a6fa6b50
decoder=2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2
deps=/tmp/vfdeps-adf88dc
test "$(uname -sm)" = 'Linux x86_64'
valid_tools() {
    local tool
    for tool in verifast refinement-checker vf-rust-mir-exporter; do
        [[ -x $1/bin/$tool ]] || return 1
    done
    [[ -f $1/bin/rust/std/lib.rsspec && -f $1/tests/rust/unverified/platform/spec/lib.rsspec ]]
}

if ! rustup run "$tc" rustc --version >/dev/null 2>&1; then
    rustup toolchain install "$tc" --profile minimal >&2
fi
installed=$(rustup component list --toolchain "$tc" --installed)
for component in rustc-dev rust-src llvm-tools-preview; do
    if ! grep -Eq "^${component%-preview}(-x86_64-unknown-linux-gnu)?$" <<< "$installed"; then
        rustup component add --toolchain "$tc" "$component" >&2
    fi
done
if ! rustup target list --toolchain "$tc" --installed | grep -Fxq aarch64-unknown-linux-gnu; then
    rustup target add --toolchain "$tc" aarch64-unknown-linux-gnu >&2
fi
key=$(cd "$here" && sha256sum verifast-core.patch build-linux-tools.sh platform.Cargo.lock | sha256sum | cut -d' ' -f1)
if [[ -n ${ATOMIC_VERIFAST_DIR:-} ]]; then
    if [[ ! -f $ATOMIC_VERIFAST_DIR/complete || $(<"$ATOMIC_VERIFAST_DIR/complete") != "$key" ]] || ! valid_tools "$ATOMIC_VERIFAST_DIR"; then
        echo "Incomplete or stale ATOMIC_VERIFAST_DIR (expected build key $key): $ATOMIC_VERIFAST_DIR" >&2
        exit 1
    fi
    realpath "$ATOMIC_VERIFAST_DIR"
    exit
fi

cache=${ATOMIC_TOOL_CACHE:-${RUNNER_TEMP:-$HOME/.verifast}/atomic-verifast-5b7d6f52}
mkdir -p "$cache"
cache=$(realpath "$cache")
dest=$cache/$key
exec 9>"$cache/build.lock"
flock 9
if [[ -f $dest/complete && $(<"$dest/complete") == "$key" ]] && valid_tools "$dest"; then
    echo "$dest"
    exit
fi
stage=$(mktemp -d "$cache/.build.XXXXXXXX")
deps_tmp=
cleanup() {
    rm -rf -- "$stage"
    if [[ -n $deps_tmp ]]; then rm -rf -- "$deps_tmp"; fi
}
trap cleanup EXIT
fetch() {
    curl --fail --location --silent --show-error --retry 3 --proto '=https' "$1" -o "$stage/download"
    printf '%s  %s\n' "$2" "$stage/download" | sha256sum -c >&2
}
mkdir "$stage/vf" "$stage/decoder" "$stage/commands"
fetch "https://codeload.github.com/verifast/verifast/tar.gz/$base" 8995b3cb008c9110c14284702f99cec91426c7547067c7c08fbab5f9b93eb0b1
tar xf "$stage/download" --strip-components=1 -C "$stage/vf"
fetch "https://codeload.github.com/btj/capnpc-ocaml-decoder/tar.gz/$decoder" 29c8025b7fbf96213db5a07fef707e214a4f7547b84a89faf9816cd0ad117b59
tar xf "$stage/download" --strip-components=1 -C "$stage/decoder"
# The prebuilt OCaml tools use this absolute prefix internally.
deps_sha=8d022c93d51a1d13ec1e782d767c60462405f6865d5ee416f82d6234e93ee580
# The prefix is shared even by builds using different ATOMIC_TOOL_CACHE values.
# Check payload names, modes, symlinks and bytes against the verified release.
tree_sha=71c349ae1e2d471c404cce9880de25b73766bec3742e2de033a5c402402c6d10
marker=.atomic-vfdeps-sha256
verify_deps() {
    local digest
    [[ -d $1 && ! -L $1 ]] || return 1
    digest=$(LC_ALL=C tar --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner \
        --format=gnu --exclude="./$marker" -cf - -C "$1" . | sha256sum)
    [[ ${digest%% *} == "$tree_sha" ]]
}
exec 8>>"$deps.lock"
flock 8
if [[ ! -e $deps && ! -L $deps ]]; then
    fetch https://github.com/verifast/vfdeps/releases/download/25.01/vfdeps-adf88dc-linux.txz "$deps_sha"
    deps_tmp=$(mktemp -d /tmp/atomic-vfdeps.XXXXXXXX)
    tar xpf "$stage/download" -C "$deps_tmp"
    extracted=$deps_tmp/vfdeps-adf88dc
    verify_deps "$extracted" || { echo 'Invalid extracted vfdeps payload' >&2; exit 1; }
    printf '%s\n' "$deps_sha" > "$extracted/$marker"
    mv -T "$extracted" "$deps"
else
    verify_deps "$deps" || { echo "Invalid vfdeps payload in $deps" >&2; exit 1; }
    if [[ ! -e $deps/$marker && ! -L $deps/$marker ]]; then
        # Adopt an existing verified installation without replacing it.
        printf '%s\n' "$deps_sha" > "$deps/$marker"
    fi
    [[ -f $deps/$marker && ! -L $deps/$marker && $(<"$deps/$marker") == "$deps_sha" ]] ||
        { echo "Invalid vfdeps marker in $deps" >&2; exit 1; }
fi
flock -u 8
export GIT_CEILING_DIRECTORIES="$stage"
git -C "$stage/vf" apply --check "$here/verifast-core.patch"
git -C "$stage/vf" apply --whitespace=nowarn "$here/verifast-core.patch"
export PATH="$stage/commands:$deps/bin:$PATH" CAPNP_INC_DIR="$deps/include"
export LD_LIBRARY_PATH="$deps/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0 DUNE_CACHE=disabled
export RAYON_NUM_THREADS=1 MALLOC_ARENA_MAX=2
ulimit -S -v 8388608
printf '#!/bin/sh\nexec %s/bin/dune "$@" -j 1\n' "$deps" > "$stage/commands/dune"
chmod +x "$stage/commands/dune"
cargo "+$tc" build --release --locked -j1 --manifest-path "$stage/decoder/Cargo.toml" >&2
export PATH="$stage/decoder/target/release:$PATH"
cargo "+$tc" build --release --locked -j1 --manifest-path "$stage/vf/src/rust_frontend/vf_mir_exporter/Cargo.toml" --target-dir "$stage/exporter" >&2
cp "$stage/exporter/release/vf_mir_exporter" "$stage/vf/bin/vf-rust-mir-exporter"
make -C "$stage/vf/src" -j1 VFVERSION="atomic-${base:0:8}" WITHOUT_LABLGTK=1 ../bin/verifast ../bin/refinement-checker >&2
mkdir -p "$stage/install/tests/rust/unverified"
cp -a "$stage/vf/bin" "$stage/install/bin"
cp -a "$stage/vf/tests/rust/unverified/platform" "$stage/install/tests/rust/unverified/"
cp "$here/platform.Cargo.lock" "$stage/install/tests/rust/unverified/platform/Cargo.lock"
valid_tools "$stage/install"
echo "$key" > "$stage/install/complete"
if [[ -e $dest ]]; then mv -T "$dest" "$stage/incomplete"; fi
mv -T "$stage/install" "$dest"
echo "$dest"
