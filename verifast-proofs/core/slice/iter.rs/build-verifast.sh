#!/bin/bash
# Builds the VeriFast that this proof needs: the source of release 26.10 plus verifast-26.10.patch.
#
#   bash build-verifast.sh DIRECTORY
#
# The result is DIRECTORY/bin/verifast and DIRECTORY/bin/refinement-checker. Everything is kept in DIRECTORY, except
# the Rust toolchain, which rustup installs in its usual place. No root access is needed. If DIRECTORY already holds
# a finished build of the same source, nothing is done.
#
# Needs: rustup, git, curl, tar, bzip2, make and a C and C++ compiler (all are on GitHub's ubuntu-24.04 runner).
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
[ $# = 1 ] || { echo "usage: build-verifast.sh DIRECTORY" >&2; exit 2; }
mkdir -p "$1"
out=$(cd "$1" && pwd)

# ---- What is pinned ----

# The commit of VeriFast release 26.10, and the Git tree of the source once the patch is applied. A Git tree hash
# covers the name, the mode and the content of every file. After the patch, the folders src and bin are those of
# commit 0ab453150af65c972d684f68dbba918779568587 of https://github.com/tonygair/verifast (branch
# ch18-emptymut-2026-12-24): commit f8144515 (branch ch18-trusted-2026-12-17) with the two changes that README.md
# lists ("Where it comes from").
VF_REPO=https://github.com/verifast/verifast
VF_COMMIT=f76012fb518703b1d98e243ac4f487f16877cfcb
VF_PATCHED_TREE=f0012c8a48821de370913f8fb114a062a68a561b

# The Rust toolchain of VeriFast 26.10. The SHA-256 is that of its manifest, which in turn has the SHA-256 of every
# component; rustup checks those.
RUST=nightly-2026-09-25
RUST_MANIFEST=https://static.rust-lang.org/dist/2026-09-25/channel-rust-nightly.toml
RUST_MANIFEST_SHA256=de893791a35cf258434a767d6d9009c261e052b741f420b99be64907014f5a70

# VeriFast's own package of OCaml, Z3 and Cap'n Proto. The values are those in VeriFast's setup-build.sh.
VFDEPS=vfdeps-adf88dc
VFDEPS_URL=https://github.com/verifast/vfdeps/releases/download/25.01
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64)
    VFDEPS_FILE=$VFDEPS-linux.txz
    VFDEPS_SHA256=8d022c93d51a1d13ec1e782d767c60462405f6865d5ee416f82d6234e93ee580
    libpath=LD_LIBRARY_PATH ;;
  Darwin-arm64)
    VFDEPS_FILE=$VFDEPS-macos-aarch64.txz
    VFDEPS_SHA256=8bd48b02aa1887321d28b8490fe5803ea045845324f5d2adf49e72ddb6643bc1
    libpath=DYLD_LIBRARY_PATH
    export MACOSX_DEPLOYMENT_TARGET=14.0 ;;
  *)
    echo "This script supports Linux on x86_64 and macOS on arm64." >&2; exit 1 ;;
esac

# A code generator that VeriFast's build calls. Cargo checks its dependencies against its Cargo.lock.
DECODER_REPO=https://github.com/btj/capnpc-ocaml-decoder
DECODER_COMMIT=2d6606d9b59cd0c88a66729f3f076c10c0c8e0b2

# ---- Helpers ----

step() { echo "== $*"; }
die() { echo "::error::$*" >&2; exit 1; }

sha256_of() {
  if command -v sha256sum > /dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d ' ' -f 1
}

# download URL FILE SHA256
download() {
  curl --fail --silent --show-error --location --proto '=https' --retry 3 --output "$2" "$1"
  local actual
  actual=$(sha256_of "$2")
  [ "$actual" = "$3" ] || die "$1 has SHA-256 $actual, expected $3"
}

# ---- Already built? ----

if [ -e "$out/finished" ] && [ "$(cat "$out/finished")" = "$VF_PATCHED_TREE" ]; then
  step "VeriFast with source tree $VF_PATCHED_TREE is already built in $out"
  exit 0
fi
[ -z "$(ls -A "$out")" ] || die "$out is not empty and has no finished build of this source. Remove it and try again."

# ---- Source: fetch, patch, check ----

step "VeriFast source: $VF_COMMIT plus verifast-26.10.patch"
git init --quiet "$out/source"
cd "$out/source"
git config core.autocrlf false
git fetch --quiet --depth 1 "$VF_REPO" "$VF_COMMIT"
git checkout --quiet --detach FETCH_HEAD
[ "$(git rev-parse HEAD)" = "$VF_COMMIT" ] || die "fetched $(git rev-parse HEAD), expected $VF_COMMIT"
git apply --index --whitespace=nowarn "$here/verifast-26.10.patch"
tree=$(git write-tree)
[ "$tree" = "$VF_PATCHED_TREE" ] || die "the patched VeriFast source has tree $tree, expected $VF_PATCHED_TREE"
git diff --quiet || die "the files in $out/source differ from the checked tree"

# ---- Tools ----

step "Rust toolchain $RUST"
download "$RUST_MANIFEST" "$out/rust-manifest.toml" "$RUST_MANIFEST_SHA256"
rustup toolchain install "$RUST" --no-self-update --profile minimal --component rustc-dev,llvm-tools-preview \
  --target x86_64-unknown-linux-gnu,aarch64-unknown-linux-gnu
export RUSTUP_TOOLCHAIN=$RUST

step "$VFDEPS_FILE"
download "$VFDEPS_URL/$VFDEPS_FILE" "$out/$VFDEPS_FILE" "$VFDEPS_SHA256"
tar -xjf "$out/$VFDEPS_FILE" -C "$out"
rm "$out/$VFDEPS_FILE"
deps=$out/$VFDEPS

# The package was built for a fixed place. These settings let it work from here.
cat > "$out/findlib.conf" <<CONF
destdir="$deps/lib/ocaml"
path="$deps/lib/ocaml"
ocamlc="ocamlc.opt"
ocamlopt="ocamlopt.opt"
ocamldep="ocamldep.opt"
ocamldoc="ocamldoc.opt"
CONF
export OCAMLFIND_CONF=$out/findlib.conf OCAMLLIB=$deps/lib/ocaml OCAMLPATH=$deps/lib/ocaml
export CAPNP_BIN=$deps/bin CAPNP_INCLUDE=$deps/include CAPNP_LIBS=$deps/lib
export WITHOUT_LABLGTK=yes
export "$libpath=$deps/lib"
export PATH=$out/decoder/bin:$deps/bin:$PATH

step "capnpc-ocaml-decoder $DECODER_COMMIT"
cargo install --quiet --locked --git "$DECODER_REPO" --rev "$DECODER_COMMIT" --root "$out/decoder"

# ---- Build ----

step "Building VeriFast"
cd "$out/source/src"
for target in ../bin/verifast ../bin/refinement-checker build-vf-rust-mir-exporter; do
  make "$target" >> "$out/build.log" 2>&1 || { tail -n 50 "$out/build.log"; die "building $target failed"; }
done

# Wrappers that set what the tools need to run: the shared library of Z3, and the right Rust toolchain, whatever
# rust-toolchain.toml says in the folder where they are called.
mkdir "$out/bin"
for tool in verifast refinement-checker; do
  cat > "$out/bin/$tool" <<WRAPPER
#!/bin/bash
export RUSTUP_TOOLCHAIN=$RUST $libpath="$deps/lib"
exec "$out/source/bin/$tool" "\$@"
WRAPPER
  chmod +x "$out/bin/$tool"
done

echo "$VF_PATCHED_TREE" > "$out/finished"
step "Built $out/bin/verifast and $out/bin/refinement-checker"
