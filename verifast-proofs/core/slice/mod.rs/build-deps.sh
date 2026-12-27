#!/bin/bash

# Shared helper sourced by core/slice/mod.rs{,-negative}/verify.sh.
# Builds a temporary no-dep `safety` proc-macro crate and a temporary `core`
# metadata crate from nightly-2026-09-25's `rust-src` with inherent `[T]`
# methods narrowed to `pub(crate)` and `slice_len_fn` removed so the repository's
# unmodified `library/core/src/slice/mod.rs` can be verified with stock VeriFast 26.10.

sed_inplace() {
  local expr="$1"
  local file="$2"
  sed -E "$expr" "$file" > "$file.tmp"
  mv "$file.tmp" "$file"
}

build_slice_vf_deps() {
  local out_dir="$1"
  local toolchain="nightly-2026-09-25"
  local sysroot
  sysroot=$(rustc "+$toolchain" --print sysroot)

  if [ ! -d "$sysroot/lib/rustlib/src/rust/library/core" ]; then
    rustup component add --toolchain "$toolchain" rust-src
  fi

  cat > "$out_dir/safety.rs" <<'EOF'
extern crate proc_macro;
use proc_macro::TokenStream;
#[proc_macro_attribute]
pub fn requires(_a: TokenStream, i: TokenStream) -> TokenStream {
    i
}
#[proc_macro_attribute]
pub fn ensures(_a: TokenStream, i: TokenStream) -> TokenStream {
    i
}
#[proc_macro_attribute]
pub fn loop_invariant(_a: TokenStream, i: TokenStream) -> TokenStream {
    i
}
#[proc_macro_attribute]
pub fn invariant(_a: TokenStream, i: TokenStream) -> TokenStream {
    i
}
#[proc_macro_derive(Invariant)]
pub fn derive_invariant(_i: TokenStream) -> TokenStream {
    TokenStream::new()
}
EOF
  rustc "+$toolchain" --edition 2021 --crate-type proc-macro --crate-name safety \
    "$out_dir/safety.rs" -o "$out_dir/libsafety.so"

  cp -a "$sysroot/lib/rustlib/src/rust/library" "$out_dir/library"

  # Hide inherent slice methods from downstream crates and drop duplicate lang/diagnostic items.
  sed_inplace '/#\[lang = "slice_len_fn"\]/d' "$out_dir/library/core/src/slice/mod.rs"
  sed_inplace '/#\[rustc_diagnostic_item = /d' "$out_dir/library/core/src/slice/mod.rs"
  sed_inplace 's/^    pub (((const|unsafe|async) )*)fn /    pub(crate) \1fn /g' \
    "$out_dir/library/core/src/slice/mod.rs"
  sed_inplace 's/^mod (ascii|cmp|iter|raw|rotate|specialize);$/#[unstable(feature = "slice_internals", issue = "none")] pub mod \1;/; s/^pub\(crate\) mod index;$/#[unstable(feature = "slice_internals", issue = "none")] pub mod index;/' \
    "$out_dir/library/core/src/slice/mod.rs"

  # Re-expose the slice-internal items referenced by `library/core/src/slice/mod.rs`.
  sed_inplace 's/pub\(super\) trait SliceContains/pub trait SliceContains/' \
    "$out_dir/library/core/src/slice/cmp.rs"
  sed_inplace 's/pub\(super\) trait SpecFill/pub trait SpecFill/' \
    "$out_dir/library/core/src/slice/specialize.rs"
  sed_inplace 's/pub\(super\) const unsafe fn ptr_rotate/pub const unsafe fn ptr_rotate/' \
    "$out_dir/library/core/src/slice/rotate.rs"
  sed_inplace 's/^pub\(crate\) mod select;$/#[unstable(feature = "slice_internals", issue = "none")] pub mod select;/' \
    "$out_dir/library/core/src/slice/sort/mod.rs"
  sed_inplace 's/pub\(crate\) fn partition_at_index/pub fn partition_at_index/' \
    "$out_dir/library/core/src/slice/sort/select.rs"
  sed_inplace 's/pub\(crate\) const fn check_language_ub/pub const fn check_language_ub/' \
    "$out_dir/library/core/src/ub_checks.rs"
  sed_inplace 's/^pub\(crate\) unsafe fn align_offset/#[unstable(feature = "slice_internals", issue = "none")] pub unsafe fn align_offset/' \
    "$out_dir/library/core/src/ptr/mod.rs"
  sed_inplace 's/pub\(crate\) start: Idx/#[unstable(feature = "slice_internals", issue = "none")] pub start: Idx/; s/pub\(crate\) end: Idx/#[unstable(feature = "slice_internals", issue = "none")] pub end: Idx/' \
    "$out_dir/library/core/src/ops/range.rs"
  sed_inplace 's/^    pub\((super|crate)\) (((const|unsafe) )*)fn new\(/    #[unstable(feature = "slice_internals", issue = "none")] pub \2fn new(/g' \
    "$out_dir/library/core/src/slice/iter.rs"
  sed_inplace 's/^        pub\((super|crate)\) (((const|unsafe) )*)fn new\(/        #[unstable(feature = "slice_internals", issue = "none")] pub \2fn new(/g' \
    "$out_dir/library/core/src/slice/iter/macros.rs"
  sed_inplace 's/^    pub\((super|crate)\) (((const|unsafe) )*)fn new\(/    #[unstable(feature = "slice_internals", issue = "none")] pub \2fn new(/g' \
    "$out_dir/library/core/src/slice/ascii.rs"

  rustc "+$toolchain" --edition 2024 --crate-type lib --crate-name core --emit=metadata \
    -Z force-unstable-if-unmarked -A warnings \
    -o "$out_dir/libcore.rmeta" "$out_dir/library/core/src/lib.rs"
}

stage_slice_vf_crate() {
  local src_dir="$1"
  local dst_dir="$2"
  mkdir -p "$dst_dir/slice"
  cp "$src_dir/lib.rs" "$dst_dir/lib.rs"
  cp "$src_dir/slice/mod.rs" "$dst_dir/slice/mod.rs"
  local sub
  for sub in ascii cmp index iter memchr raw rotate sort specialize; do
    cat > "$dst_dir/slice/$sub.rs" <<EOF
#![allow(unused_imports)]
#[stable(feature = "rust1", since = "1.0.0")]
pub use core::slice::$sub::*;
EOF
  done
}
