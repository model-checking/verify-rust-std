#!/usr/bin/env bash
# Build a patched VeriFast from the base of the patch series and pair it with the
# 26.10 release tools.
set -euo pipefail

proof_dir=$(cd -- "$(dirname -- "$0")" && pwd)
work=$(realpath -m -- "${1:?usage: build-verifast.sh NEW_BUILD_DIRECTORY [ARCHIVES]}")
archives=${2:+$(realpath -- "$2")}
mkdir -- "$work"
cd -- "$work"

download() {
    local file=$1 url=$2 digest=$3
    if [[ -n $archives && -f $archives/$file ]]; then
        cp -- "$archives/$file" "$file"
    else
        curl --fail --location --retry 2 --output "$file" "$url"
    fi
    echo "$digest  $file" | sha256sum --check --strict
}

# The patch series is based on VeriFast master 0a83dba, which differs from the
# 26.10 release (f76012fb) in eight files, none of them under bin/. The build
# fails unless the patched source has exactly the tree of the last patch's
# commit on the fork (upstream/05-const-generic-atomic-intrinsics, 724abf10).
source_commit=0a83dba42db7ce0b445034ece5298afe980e57dc
patched_tree=0fbb82cafa6ec684eb12669e9c8cbbafdc51cf34
if [[ -n $archives && -f $archives/source.tgz ]] || \
    curl --fail --location --retry 2 --output source.tgz \
        "https://api.github.com/repos/verifast/verifast/tarball/$source_commit"; then
    # No archive digest: GitHub does not guarantee stable bytes for a commit
    # tarball. The tree check after patching covers every file instead.
    [[ -f source.tgz ]] || cp -- "$archives/source.tgz" source.tgz
    mkdir source
    tar -xzf source.tgz -C source --strip-components=1
else
    # Some networks block the tarball endpoint. Fall back to fetching the commit.
    git init --quiet source
    git -C source fetch --quiet --depth 1 https://github.com/verifast/verifast "$source_commit"
    git -C source checkout --quiet FETCH_HEAD
    [[ $(git -C source rev-parse HEAD) == "$source_commit" ]] ||
        { echo "Fetched the wrong VeriFast commit" >&2; exit 1; }
fi
download deps.txz https://github.com/verifast/vfdeps/releases/download/25.01/vfdeps-adf88dc-linux.txz \
    8d022c93d51a1d13ec1e782d767c60462405f6865d5ee416f82d6234e93ee580
download runtime.tgz https://github.com/verifast/verifast/releases/download/26.10/verifast-26.10-linux.tar.gz \
    5ad2a65997457fd5996a27f93107ef7e52c90c0d12b63b6e67f7acbc73e90efd

tar -xjf deps.txz
tar -xzf runtime.tgz

deps="$work/vfdeps-adf88dc"
runtime="$work/verifast-26.10/bin"
export PATH="$work/decoder/bin:$deps/bin:$PATH"
export OCAMLLIB="$deps/lib/ocaml" OCAMLPATH="$deps/lib/ocaml"
export OCAMLFIND_CONF="$deps/etc/findlib-relocated.conf"
export CAML_LD_LIBRARY_PATH="$deps/lib/ocaml/stublibs"
export CAPNP_INC_DIR="$deps/include" CAPNP_INCLUDE="$deps/include"
export LIBRARY_PATH="$deps/lib:$runtime"
export LD_LIBRARY_PATH="$deps/lib:$runtime"
cat > "$OCAMLFIND_CONF" <<CONFIG
destdir="$deps/lib/ocaml"
path="$deps/lib/ocaml"
ocamlc="ocamlc.opt"
ocamlopt="ocamlopt.opt"
ocamlmklib="ocamlmklib"
CONFIG

cargo +nightly-2026-09-25 install --locked --git https://github.com/btj/capnpc-ocaml-decoder \
    --rev 2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2 --root "$work/decoder"
# Make the extracted archive a repository first, so that git apply does not
# discover an enclosing checkout when the build directory is inside one.
[[ -d source/.git ]] || git init --quiet source
git -C source apply "$proof_dir/verifast-26.10.patch"
# Compare the complete patched tree, including files the patch does not touch.
git -C source add --all --force
tree=$(git -C source write-tree)
[[ $tree == "$patched_tree" ]] ||
    { echo "Patched VeriFast source has tree $tree, expected $patched_tree" >&2; exit 1; }
rust_sysroot=$(rustc +nightly-2026-09-25 --print sysroot)
LIBRARY_PATH="$LIBRARY_PATH:$rust_sysroot/lib" \
    cargo +nightly-2026-09-25 build --release --locked \
    --manifest-path source/src/rust_frontend/vf_mir_exporter/Cargo.toml
(cd source/src && dune build -j "${CARGO_BUILD_JOBS:-4}" vfconsole/vfconsole.exe refinement_checker/main.exe)
rm -- "$runtime/vf-rust-mir-exporter"
cp source/src/rust_frontend/vf_mir_exporter/target/release/vf_mir_exporter "$runtime/vf-rust-mir-exporter"
rm -- "$runtime/verifast"
cp source/src/_build/default/vfconsole/vfconsole.exe "$runtime/verifast"
rm -- "$runtime/refinement-checker"
cp source/src/_build/default/refinement_checker/main.exe "$runtime/refinement-checker"
rm -- "$runtime/rust/std/lib.rsspec"
cp source/bin/rust/std/lib.rsspec "$runtime/rust/std/lib.rsspec"
printf 'Run the patched binary with LD_LIBRARY_PATH=%s\n' "$runtime:$deps/lib"
