#!/bin/bash
# Build the patched Kani/CBMC toolchain used by the Challenge 10 proof.
# Prints the installation directory on stdout.
set -euo pipefail

# Send build output to stderr so stdout carries only the installation path.
exec 3>&1
exec 1>&2

tool_dir="$(cd "$(dirname "$0")" && pwd)"
repo_root="$(cd "$tool_dir/../.." && pwd)"
cache="${CH10_TOOLS_CACHE:-$repo_root/library/target/ch10_tools}"
key="$(cat "$tool_dir/kani.patch" "$tool_dir/cbmc.patch" "$tool_dir/build-tools.sh" | sha256sum | cut -d ' ' -f 1)"
installation="$cache/$key"

if [[ -x "$installation/kani/scripts/kani" && -x "$installation/cbmc/bin/cbmc" \
      && -x "$installation/cbmc/bin/goto-instrument" && -x "$installation/cbmc/bin/goto-cc" ]]; then
  echo "$installation" >&3
  exit 0
fi

kani_commit=87c87010eda7797d7fa14033ca68bcbe17184a63
cbmc_commit=0e8fb3b7efde9b85416cbfecbef186f79d8d15ac
kani_repo="${CH10_KANI_REPO:-https://github.com/model-checking/kani.git}"
jobs="${CH10_BUILD_JOBS:-$(nproc)}"

if [[ "$(uname -s)" != "Linux" || "$(uname -m)" != "x86_64" ]]; then
  echo "Challenge 10 toolchain builds on x86-64 Linux only" >&2
  exit 1
fi

mkdir -p "$cache"
build_dir="$(mktemp -d "$cache/.build.XXXXXX")"
publish_dir="$(mktemp -d "$cache/.install.XXXXXX")"
trap 'rm -rf "$build_dir" "$publish_dir"' EXIT

kani_src="$build_dir/kani"
git init -q "$kani_src"
git -C "$kani_src" remote add origin "$kani_repo"
git -C "$kani_src" fetch --depth 1 origin "$kani_commit" --quiet
git -C "$kani_src" checkout -q "$kani_commit"
GIT_LFS_SKIP_SMUDGE=1 git -C "$kani_src" submodule update --init --recursive --depth 1 --quiet
git -C "$kani_src" apply "$tool_dir/kani.patch"

# Build CBMC with the Challenge 10 fixes.
cbmc_src="$build_dir/cbmc-$cbmc_commit"
cbmc_archive="$build_dir/cbmc.tar.gz"
if [[ -n "${CH10_CBMC_ARCHIVE:-}" ]]; then
  cp "$CH10_CBMC_ARCHIVE" "$cbmc_archive"
else
  curl -fLsS --retry 3 -o "$cbmc_archive" "https://codeload.github.com/diffblue/cbmc/tar.gz/$cbmc_commit"
fi
tar -xf "$cbmc_archive" -C "$build_dir"
patch --fuzz=0 -p1 -d "$cbmc_src" < "$tool_dir/cbmc.patch"

# Kani's Ubuntu setup installs the build dependencies (cmake, bison, flex, z3, kissat,
# cvc5, and the official CBMC release). The patched CBMC is built below and takes
# precedence through PATH.
if [[ -z "${CH10_SKIP_DEPS:-}" ]]; then
  (cd "$kani_src" && ./scripts/setup/ubuntu/install_deps.sh)
fi

cmake -S "$cbmc_src" -B "$cbmc_src/build" \
  -DWITH_JBMC=OFF -Dsat_impl="minisat2;cadical" -DBUILD_SHARED_LIBS=OFF \
  -DCMAKE_BUILD_TYPE=Release
cmake --build "$cbmc_src/build" --target cbmc goto-instrument goto-cc -j "$jobs"

# Build Kani against the patched CBMC. `build-dev --release` creates the
# self-contained development layout under `target/kani`.
export PATH="$cbmc_src/build/bin:$PATH"
export CCACHE_DISABLE=1
(cd "$kani_src" && cargo build-dev --release)

mkdir -p "$publish_dir/kani/scripts" "$publish_dir/kani/library/kani" \
         "$publish_dir/kani/target" "$publish_dir/cbmc/bin"
cp -a "$kani_src/scripts/kani" "$publish_dir/kani/scripts/kani"
cp -a "$kani_src/library/kani/kani_lib.c" "$publish_dir/kani/library/kani/kani_lib.c"
cp -a "$kani_src/target/kani" "$publish_dir/kani/target/kani"
cp -a "$cbmc_src/build/bin/cbmc" "$cbmc_src/build/bin/goto-instrument" \
      "$cbmc_src/build/bin/goto-cc" "$publish_dir/cbmc/bin/"

mv -nT "$publish_dir" "$installation"
printf '%s\n' "$installation" >&3
