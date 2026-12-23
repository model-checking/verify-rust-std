#!/usr/bin/env bash
set -euo pipefail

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
cat > sentinel-abi.rs <<'RS'
#![no_std]
use core::{num::NonZeroUsize, ptr::NonNull};

// This pointer is constructed solely from an integer with no provenance.
const _: () = {
    let bits = unsafe { core::mem::transmute::<usize, NonZeroUsize>(usize::MAX) };
    assert!(bits.get() == NonZeroUsize::MAX.get());
    let ptr = NonNull::<u8>::without_provenance(bits);
    assert!(unsafe { core::mem::transmute::<NonNull<u8>, usize>(ptr) } == usize::MAX);
};
RS
for toolchain in nightly-2026-09-25 nightly-2026-11-21; do
    rustup run "$toolchain" rustc --edition 2024 --crate-type lib --emit metadata \
        sentinel-abi.rs -o "sentinel-$toolchain.rmeta"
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
    /^    unsafe fn copy_nonoverlapping<T>\(src: \*mut T, dst: \*mut T, count: usize\);$/ {
        if (getline != 1 || $0 != "    //@ req [?f]src[..count] |-> ?vs &*& dst[..count] |-> _;") exit 1
        if (getline != 1 || $0 != "    //@ ens [f]src[..count] |-> vs &*& dst[..count] |-> vs;") exit 1
        if (getline != 1 || $0 != "    //@ on_unwind_ens false;") exit 1
        if (getline != 1 || $0 != "    //@ terminates;") exit 1
        copies++; next
    }
    /^    fn forget<T>\(value: T\);$/ {
        print
        if (getline != 1 || $0 != "    //@ req thread_token(?t) &*& <T>.own(t, value);") exit 1
        print "    //@ req thread_token(?t);"
        forgets++; next
    }
    /^    fn produce_const_ref<T>\(/ { const_ref = 1 }
    const_ref && /^    \/\/@ ens / {
        if ($0 !~ /\[_\]ref_initialized\(result\);$/) exit 1
        $0 = substr($0, 1, length($0) - 1) " &*& [_]frac_borrow(\047static, ref_initialized_(result)) &*& [_]lifetime_token(\047static);"
        const_ref = 0; promoted++
    }
    /^    lem close_NonNull_own<T>\(t: thread_id_t, v: NonNull<T>\);$/ {
        sub(/<T>/, "<T: ?Sized>"); close_nonnull++
    }
    /^        fn unfreeze<T>\(ptr: \*T\);$/ {
        if (getline != 1 || $0 != "        //@ req [1/2](*ptr |-> ?v);") exit 1
        if (getline != 1 || $0 != "        //@ ens *ptr |-> v;") exit 1
        if (getline != 1 || $0 != "        //@ on_unwind_ens false;") exit 1
        unfreezes++; next
    }
    /^        fn unwrap\(self: Result<T, E>\) -> T;$/ { result_unwrap = 1; next }
    result_unwrap && /^        \/\/@ on_unwind_ens thread_token\(t\);$/ { result_unwrap = 0; result_unwraps++; next }
    result_unwrap { if ($0 !~ /^        (\/\/@|\/\*@|req |    |@\*\/)/) exit 1; next }
    /^    unsafe fn drop_in_place<T: \?Sized>\(to_drop: \*mut T\);$/ { drop_in_place = 1; next }
    drop_in_place && /^    \/\/@ on_unwind_ens thread_token\(t\) &\*& \*to_drop \|-> _;$/ { drop_in_place = 0; drops++; next }
    drop_in_place { if ($0 !~ /^    \/\/@ (req|ens) /) exit 1; next }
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
    # NonNull::cast drops wide metadata and cannot unwind.
    /^        \/\/@ ens result == NonNull::new\(self.as_ptr\(\) as \*U\);$/ {
        print; print "        //@ on_unwind_ens false;"; ptr_cast++; next
    }
    # Keep an outcome witness so the ordinary callback safety proof can
    # dispose of its returned allocation only on the success branch.
    /^        fn allocate(_zeroed)?<.*self: .*Self, layout: Layout\)/ { allocating = 1 }
    allocating && /^        \/\/@ req thread_token/ {
        if ($0 !~ /Allocator::<&\047a Self>\(t, self, \?alloc_id\);$/) exit 1
        $0 = "        //@ req thread_token(?t) &*& [_]Allocator_share(?k, t, self, ?alloc_id) &*& [?q]lifetime_token(k);"
        alloc_inputs++
    }
    allocating && /^        ens thread_token\(t\) &\*& Allocator/ {
        $0 = "        ens thread_token(t) &*& [q]lifetime_token(k) &*&"
        alloc_outputs++
    }
    allocating && /^            match result {$/ {
        $0 = "            exists::<option<std::result::Result<std::ptr::NonNull<[u8]>, AllocError>>>(some(result)) &*& " substr($0, 13)
        alloc_returns++
    }
    allocating && /^        \/\/@ on_unwind_ens / {
        if ($0 !~ /Allocator::<.*Self>\(t, self, alloc_id\);$/) exit 1
        $0 = "        //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k) &*& exists::<option<std::result::Result<std::ptr::NonNull<[u8]>, AllocError>>>(none);"
        allocating = 0; alloc_unwinds++
    }
    /^    fn slice_from_raw_parts_mut<T>\(data: \*T, len: usize\) -> \*\[T\];$/ {
        print "    //@ fix slice_metadata(len: usize) -> pointer_metadata;"
        slice_ptr = 1
    }
    slice_ptr && /^    \/\/@ ens / {
        if ($0 != "    //@ ens result as *T == data &*& result.len() == len;") exit 1
        $0 = substr($0, 1, length($0) - 1) " &*& (result as pointer).metadata == slice_metadata(len);"
        slice_ptr = 0; slice_post++
    }
    # The owned receiver is the temporary from Option::take().unwrap().
    # It retains a read fraction and exclusive ownership of the allocator.
    # The none witness uses the stock shared-allocator contract.
    /^        unsafe fn deallocate<.*ptr: std::ptr::NonNull<u8>, layout: Layout\);$/ {
        print; dealloc_spec = 1; next
    }
    dealloc_spec && /^        \/\/@ on_unwind_ens / {
        print "        /*@ req thread_token(?t) &*& exists::<option<Self>>(?owned) &*& alloc_block_in(?id, ptr.as_ptr(), layout) &*&"
        print "                match owned {"
        print "                    none => Allocator::<&\047a Self>(t, self, id),"
        print "                    some(a) => [1/2](*self |-> a) &*& Allocator(t, a, id)"
        print "                } &*& array_(ptr.as_ptr(), layout.size(), _) &*&"
        print "                match owned { none => true, some(a) => <Layout>.own(t, layout) }; @*/"
        print "        /*@ ens thread_token(t) &*& match owned {"
        print "                none => Allocator::<&\047a Self>(t, self, id),"
        print "                some(a) => [1/2](*self |-> a) &*& <Self>.own(t, a)"
        print "            }; @*/"
        print "        /*@ on_unwind_ens thread_token(t) &*& match owned {"
        print "                none => Allocator::<&\047a Self>(t, self, id),"
        print "                some(a) => [1/2](*self |-> a) &*& <Self>.own(t, a)"
        print "            }; @*/"
        dealloc_spec = 0; receiver_contract++; next
    }
    dealloc_spec && /^        \/\/@ (req|ens) / { next }
    # Layout::pad_to_align rounds the size up to its existing alignment.
    /^        fn pad_to_align</ { pad = 1 }
    pad && /req \[\?f\]/ { $0 = "        //@ req thread_token(?t) &*& " substr($0, index($0, "[?f]")) }
    pad && /ens \[f\]/ { $0 = "        ens thread_token(t) &*& <Layout>.own(t, result) &*& " substr($0, index($0, "[f]")) }
    pad && /if l.size\(\) % l.align\(\) == 0/ {
        print "            result.size() == l.size() + (l.align() - l.size() % l.align()) % l.align() &*& Layout::is_valid(result) == true;"
        pad = 0; padded++; next
    }
    # Layout::alignment copies its Alignment field on both pinned rustc versions.
    /result == std::mem::Alignment::new\(l.align\(\)\) &\*& result.as_nonzero_usize\(\).get\(\) == l.align\(\);$/ {
        print; print "        //@ on_unwind_ens false;"; alignment++; next
    }
    /^        fn call_once\(/ { once_call = 1 }
    once_call && /^        \/\/@ req / {
        if ($0 !~ /<Self>.own\(t, self\) &\*& <Args>.own\(t, args\);$/) exit 1
        print "        /*@ req thread_token(?t) &*& exists::<std::ops::once_mode<Args, <Self as std::ops::FnOnce<Args>>::Output>>(?mode) &*& match mode {"
        print "            none => <Self>.own(t, self) &*& <Args>.own(t, args),"
        print "            some(p) => (<Self>.verifast_fn_once)(self) == std::ops::once_signature::<Args, <Self as std::ops::FnOnce<Args>>::Output>(snd(p)) &*& (snd(p).before)(t, fst(p), args)"
        print "        }; @*/"; next
    }
    once_call && /^        \/\/@ ens / {
        if ($0 !~ /\.own\(t, result\);$/) exit 1
        print "        /*@ ens thread_token(t) &*& std::ops::once_returned::<Self, Args, <Self as std::ops::FnOnce<Args>>::Output>(self, args, result) == true &*& match mode {"
        print "            none => < <Self as std::ops::FnOnce<Args>>::Output>.own(t, result),"
        print "            some(p) => exists::<option< <Self as std::ops::FnOnce<Args>>::Output>>(some(result)) &*& (snd(p).after)(t, fst(p), args, result)"
        print "        }; @*/"; next
    }
    once_call && /^        \/\/@ on_unwind_ens / {
        if ($0 !~ /thread_token\(t\);$/) exit 1
        print "        /*@ on_unwind_ens thread_token(t) &*& match mode {"
        print "            none => true,"
        print "            some(p) => exists::<option< <Self as std::ops::FnOnce<Args>>::Output>>(none) &*& match snd(p).unwound { none => false, some(on_unwind) => on_unwind(t, fst(p), args) }"
        print "        }; @*/"
        once_call = 0; once_receipts++; next
    }
    /^        fn call_mut</ { mut_call = 1 }
    mut_call && /^        \/\/@ ens / {
        if ($0 !~ /;$/) exit 1
        $0 = substr($0, 1, length($0) - 1) " &*& std::ops::callback_returned::<Self, Args, <Self as std::ops::FnOnce<Args>>::Output>(args, result) == true;"
        mut_call = 0; receipts++
    }
    !skip { print }
    END { if (copies != 1 || forgets != 1 || unfreezes != 1 || result_unwrap || result_unwraps != 1 || drops != 1 || drop_in_place || slice_ptr || slice_post != 1 || allocating || alloc_inputs != 2 || alloc_outputs != 2 || alloc_returns != 2 || alloc_unwinds != 2 || const_ref || promoted != 1 || once_call || once_receipts != 1 || pad || ptr_cast != 1 || receiver_contract != 1 || dealloc_spec || padded != 1 || alignment != 1 || count != 1 || skip || receipts != 1 || mut_call || close_nonnull != 1 || nonnull_methods != 4 || nonnull || heap_lifetime != 1 || heap_box != 1 || heap_deallocate != 1) exit 1 }
' "$stock/rust/std/lib.rsspec" > bin/rust/std/lib.rsspec
cat "$proof_dir/arc_atomics.rsspec" "$proof_dir/arc_static.rsspec" >> bin/rust/std/lib.rsspec
# Bind the stock pointer primitive by its MIR definition path. The 26.10
# .rsspec parser cannot spell a generic mutable-pointer impl as a module.
cat > mut-byte-add.rsspec <<'SPEC'
fn cast<T: ?Sized, U>(self: *mut T) -> *mut U;
/*@ fn_once std::ops::OnceContract(std::ops::cast_input::<T,U>(), std::ops::cast_output::<T,U>(), none); @*/
//@ req true;
//@ ens result as pointer == strip_pointer_metadata(self as pointer);
//@ on_unwind_ens false;
fn with_metadata_of<T: ?Sized, U: ?Sized>(self: *mut T, meta: *const U) -> *mut U;
//@ req true;
//@ ens result as pointer == pointer_ctor((self as pointer).provenance, (self as pointer).address, (meta as pointer).metadata);
//@ on_unwind_ens false;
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
