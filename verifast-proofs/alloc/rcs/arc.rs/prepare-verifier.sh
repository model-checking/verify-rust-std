#!/usr/bin/env bash
set -euo pipefail

# 26.10 cannot compare MIR RawPtr field projections. Keep both as_ptr
# definitions verbatim for native refinement. For VeriFast, move only the
# adjacent contract comments inside their signatures. Every Rust token is
# taken from the input, including when the negative gate supplies a mutation.
if [[ ${1:-} == --proof-source ]]; then
    awk '
        /^    \/\/\| / {
            if (index($0, "/*") || index($0, "*/")) exit 1
            line = substr($0, 9)
            if (in_proof) {
                if (line ~ /^[[:space:]]*}$/) { line = "    } @*/"; in_proof = 0 }
            } else if (line == "safety_proof {") { line = "    /*@ " line; in_proof = 1 }
            else if (line ~ /^(req|ens|on_unwind_ens) /) line = "    /*@ " line " @*/"
            else exit 1
            contract = contract line "\n"
            next
        }
        contract != "" {
            if ($0 != "    pub fn as_ptr(this: &Self) -> *const T {" &&
                $0 != "    pub fn as_ptr(&self) -> *const T {") exit 1
            if (in_proof || ++seen[$0] != 1) exit 1
            sub(/ \{$/, ""); print
            sub(/\n$/, "", contract)
            print contract " {"
            contract = ""; next
        }
        { print }
        END { if (length(seen) != 2 || contract != "") exit 1 }
    ' "$2"
    exit
fi

# Assemble the private verifier used by both the whole-crate run and controls.
proof_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
cd -- "$1"

ensure_toolchain() {
    local tc=$1
    shift
    if ! rustup run "$tc" rustc --version >/dev/null 2>&1; then
        rustup toolchain install "$tc" --profile minimal >&2
    fi
    local installed component
    installed=$(rustup component list --toolchain "$tc" --installed)
    for component in "$@"; do
        if ! grep -Eq "^${component%-preview}(-|$)" <<< "$installed"; then
            rustup component add --toolchain "$tc" "$component" >&2
        fi
    done
}

stock=${VERIFAST_HOME:-${VFTOOLCHAINS:-$HOME/.verifast/toolchains}/verifast-26.10}/bin
if [[ ! -f $stock/VERSION && -z ${VERIFAST_HOME:-} ]]; then
    (
        export VFVERSION=26.10
        . "$proof_dir/../../../setup-verifast-home"
    ) >&2
fi
stock=$(cd -- "$stock" && pwd -P)
read -r version < "$stock/VERSION"
[[ $version == 26.10 ]] || { echo "Expected VeriFast 26.10, found $version" >&2; exit 1; }
ensure_toolchain nightly-2026-09-25 rustc-dev rust-src llvm-tools-preview
ensure_toolchain nightly-2026-11-21 rust-src
patched=$(bash "$proof_dir/build-verifast.sh")
# Validate the concrete scalar-to-address fact used by the weak sentinel on
# the same target as the MIR exporter and repository compiler.
for toolchain in nightly-2026-09-25 nightly-2026-11-21; do
    rustup run "$toolchain" rustc --edition 2024 --crate-type lib --emit metadata \
        "$proof_dir/tests/sentinel-abi.rs" -o "sentinel-$toolchain.rmeta"
done
# The Rust frontend resolves std/lib.rsspec relative to its executable.
mkdir -p bin/rust/std
cp "$patched"/{verifast,vf-rust-mir-exporter,refinement-checker,libz3.so} bin/
for entry in "$stock"/*; do
    case ${entry##*/} in rust|verifast|vf-rust-mir-exporter|refinement-checker|libz3.so) continue ;; esac
    ln -s "$entry" bin/
done
for entry in "$stock"/rust/*; do
    case ${entry##*/} in std|aliasing.rsspec|rust_belt) continue ;; esac
    ln -s "$entry" bin/rust/
done
# These rules operate on pointer tags and keep the original lifetime and
# sharing obligations. Arc's DST tail can be a slice, str or a trait object.
# Lifetime shortening and Send transfer only the interpretation of that tail.
mkdir -p bin/rust/rust_belt
for entry in "$stock"/rust/rust_belt/*; do
    case ${entry##*/} in aliasing.rsspec|general.rsspec) continue ;; esac
    ln -s "$entry" bin/rust/rust_belt/
done
for spec in aliasing.rsspec rust_belt/aliasing.rsspec rust_belt/general.rsspec; do
    expected=1
    if [[ $spec == aliasing.rsspec ]]; then expected=2; fi
    if [[ $spec == rust_belt/general.rsspec ]]; then expected=7; fi
    awk -v expected="$expected" '
        /^(lem precreate_ref|fn create_ref|fn reborrow_ref_implicit|lem init_ref_share|lem share_mono|lem share_full_borrow_m|lem share_full_borrow|lem close_full_borrow_content|lem Send::send)<T>\(/ {
            sub(/<T>/, "<T: ?Sized>"); changed++
        }
        /^lem close_ref_mut_own<\047a, T>\(/ { sub(/, T>/, ", T: ?Sized>"); changed++ }
        { print }
        END { if (changed != expected) exit 1 }
    ' "$stock/rust/$spec" > "bin/rust/$spec"
done
awk '
    /^    lem close_NonNull_own<T>\(t: thread_id_t, v: NonNull<T>\);$/ {
        sub(/<T>/, "<T: ?Sized>"); close_nonnull++
    }
    /^    mod atomic \{$/ { count++; skip = 1; next }
    skip && /^    }$/ { skip = 0; next }
    /^        fn without_provenance\(addr: std::num::NonZero<usize>\) -> NonNull<T>;$/ ||
    /^        unsafe fn new_unchecked\(ptr: \*mut T\) -> NonNull<T>;$/ || /^        fn as_ptr\(self: NonNull<T>\) -> \*mut T;$/ ||
    /^        unsafe fn as_ref<\047a, \047b>\(self: &\047b NonNull<T>\) -> &\047a T;$/ {
        nonnull = 1; nonnull_methods++; next
    }
    nonnull && /^        \/\/@ on_unwind_ens false;$/ { nonnull = 0; next }
    nonnull { if ($0 !~ /^        \/\/@ (req|ens) /) exit 1; next }
    # Challenge 27 limits allocator inputs to Global and System. References
    # to these allocators carry the same allocation ID as the allocator.
    /^        ens Allocator::<A>\(t, alloc, alloc_id\) &\*& lifetime_inclusion\(lft_of_type::<A>\(\), alloc_id.lft\) == true;$/ {
        $0 = substr($0, 1, length($0) - 1) " &*& alloc_id.lft == \047static;"
        heap_lifetime++
    }
    /^        ens points_to_at_lft\(alloc_id.lft, result.0.as_ptr\(\), value\) &\*&$/ {
        $0 = "        ens *result.0.as_ptr() |-> value &*&"
        heap_box++
    }
    /alloc_block_in\(alloc_id, ptr.as_ptr\(\), layout\) &\*& array_at_lft_\(alloc_id.lft, ptr.as_ptr\(\), layout.size\(\), _\);$/ {
        sub(/array_at_lft_\(alloc_id.lft, /, "array_("); heap_deallocate++
    }
    # Layout::alignment copies its Alignment field on both pinned rustc versions.
    /result == std::mem::Alignment::new\(l.align\(\)\) &\*& result.as_nonzero_usize\(\).get\(\) == l.align\(\);$/ {
        print; print "        //@ on_unwind_ens false;"; alignment++; next
    }
    /^        fn call_mut</ { mut_call = 1 }
    mut_call && /^        \/\/@ ens / {
        if ($0 !~ /;$/) exit 1
        $0 = substr($0, 1, length($0) - 1) " &*& std::ops::callback_returned::<Self, Args, <Self as std::ops::FnOnce<Args>>::Output>(args, result) == true;"
        mut_call = 0; receipts++
    }
    !skip { print }
    END { if (alignment != 1 || count != 1 || skip || receipts != 1 || mut_call || close_nonnull != 1 || nonnull_methods != 4 || nonnull || heap_lifetime != 1 || heap_box != 1 || heap_deallocate != 1) exit 1 }
' "$stock/rust/std/lib.rsspec" > bin/rust/std/lib.rsspec
cat "$proof_dir/arc_atomics.rsspec" "$proof_dir/arc_static.rsspec" >> bin/rust/std/lib.rsspec
# Bind the stock pointer primitive by its MIR definition path. The 26.10
# .rsspec parser cannot spell a generic mutable-pointer impl as a module.
cat > mut-byte-add.rsspec <<'SPEC'
unsafe fn byte_add<T: ?Sized>(self: *mut T, count: usize) -> *mut T;
/*@ req [?f]array_(strip_pointer_metadata(self as pointer) as *u8, ?n, ?bytes) &*& count <= n &*& n <= isize::MAX; @*/
/*@ ens [f]array_(strip_pointer_metadata(self as pointer) as *u8, n, bytes) &*& result as pointer == ptr_add(self as pointer, count); @*/
//@ on_unwind_ens false;
SPEC
printf '%s\n' 'std::ptr::mut_ptr::<impl *mut T>=mut-byte-add.rsspec' > pointer-spec
export RUSTUP_TOOLCHAIN=nightly-2026-09-25
RUSTC=${RUSTC:-$(rustup which --toolchain "$RUSTUP_TOOLCHAIN" rustc)}
if ! "$RUSTC" -vV | awk '$1 == "commit-hash:" && $2 == "f7575a9da8e4a4fca3b5668d5a2ea7476db44b3f" { ok = 1 } END { exit !ok }'; then
    echo "RUSTC must match the VeriFast 26.10 MIR exporter ($RUSTUP_TOOLCHAIN)" >&2
    exit 1
fi
cat > safety.rs <<'RS'
extern crate proc_macro;
use proc_macro::TokenStream;

#[proc_macro_attribute]
pub fn requires(_: TokenStream, item: TokenStream) -> TokenStream { item }

#[proc_macro_attribute]
pub fn ensures(_: TokenStream, item: TokenStream) -> TokenStream { item }
RS
safety_lib=$("$RUSTC" --crate-type proc-macro --print file-names safety.rs)
"$RUSTC" --crate-type proc-macro safety.rs -o "$safety_lib"

# The September sysroot exports the trap at core::process::abort_immediate.
cat > arc_core.rs <<'RS'
#![no_std]
#![feature(abort_immediate, core_intrinsics)]
#![allow(internal_features)]
pub use core::*;
pub mod intrinsics {
    pub use core::intrinsics::*;
    pub use core::process::abort_immediate;
}
RS
"$RUSTC" --edition 2024 --crate-name core -Cmetadata=arc_compat --crate-type rlib arc_core.rs -o libarc_core.rlib
rust_src=$("$RUSTC" --print sysroot)/lib/rustlib/src/rust/library
# Omit sysroot alloc's own Arc and ArcWeak diagnostic items.
"$RUSTC" --edition 2024 --crate-name alloc --crate-type rlib --cfg no_sync \
    --emit metadata -Cmetadata=challenge27 "$rust_src/alloc/src/lib.rs" -o liballoc.rmeta
rust_flags="--edition 2024 -Cpanic=unwind -Zcrate-attr=feature(abort_immediate) --extern safety=$safety_lib --extern core=libarc_core.rlib --extern alloc=liballoc.rmeta"
printf '%s\n' "$rust_flags" > rust-flags
