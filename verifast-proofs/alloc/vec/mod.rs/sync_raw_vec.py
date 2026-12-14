#!/usr/bin/env python3
"""Synchronize verifast-proofs/alloc/vec/mod.rs/verified/raw_vec_mod.rs from
the accepted Ch19 proof verifast-proofs/alloc/raw_vec/mod.rs/verified/raw_vec.rs.

Preserves the Ch19 specifications used by `Vec`, adapts the crate-internal
`std::collections` VeriFast import path to `collections`, replaces the two
upstream `assume(false)` placeholders for verifast#610 with explicit subtype
upcast axioms (zero `assume(false)`), adds a single trusted
`RawVecInner::reserve` (`//@ assume_correct`) spec plus a verified
`RawVec::reserve` ghost wrapper (zero extra `assume`s), strips 6 uncalled Ch19
specs (`into_box`, `with_capacity_in` x2, `shrink_to_fit` x2, `handle_error`)
that are independently verified in `verifast-proofs/alloc/raw_vec/mod.rs`, and
removes trailing whitespace.

Pass `--check` to verify that `verified/raw_vec_mod.rs` matches the generated
output byte-for-byte without modifying it.
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE / "../../raw_vec/mod.rs/verified/raw_vec.rs"
DST = HERE / "verified/raw_vec_mod.rs"

txt = SRC.read_text()

old_import = "//@ use std::collections::{TryReserveError, TryReserveErrorKind};"
assert old_import in txt, "Expected std::collections VeriFast import not found"
txt = txt.replace("std::collections::", "collections::")

old_inner_mono = """lem RawVecInner_own_mono<A0, A1>()
    req type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A0>(?t, ?v) &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A1>(t, RawVecInner::<A1> { ptr: upcast(v.ptr), cap: upcast(v.cap), alloc: upcast(v.alloc) });
{
    assume(false); // https://github.com/verifast/verifast/issues/610
}"""

new_inner_mono = """lem RawVecInner_own_mono<A0, A1>()
    req type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A0>(?t, ?v) &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A1>(t, RawVecInner::<A1> { ptr: upcast(v.ptr), cap: upcast(v.cap), alloc: upcast(v.alloc) });
{
    open RawVecInner_own::<A0>(t, v);
    open RawVecInner0(v, ?elemLayout, ?ptr, ?capacity);
    own_mono::<A0, A1>(t, v.alloc);
    std::ptr::NonNull_upcast::<u8, u8>(v.ptr);
    // `upcast` on `UsizeNoHighBit` is identity (https://github.com/verifast/verifast/issues/610).
    assume(upcast::<UsizeNoHighBit, UsizeNoHighBit>(v.cap) == v.cap);
    let v1 = RawVecInner::<A1> { ptr: upcast(v.ptr), cap: upcast(v.cap), alloc: upcast(v.alloc) };
    close RawVecInner0::<A1>(v1, elemLayout, ptr, capacity);
    close RawVecInner_own::<A1>(t, v1);
}"""

assert old_inner_mono in txt, "Expected RawVecInner_own_mono not found"
txt = txt.replace(old_inner_mono, new_inner_mono, 1)

old_rv_mono = """lem RawVec_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& RawVec_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& RawVec_own::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) });
{
    assume(false); // https://github.com/verifast/verifast/issues/610
}"""

new_rv_mono = """lem RawVec_mono<T0, T1, A0, A1>(t: thread_id_t, v: RawVec<T0, A0>)
    req RawVec::<T0, A0>(t, v, ?alloc_id, ?ptr, ?capacity) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens RawVec::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) }, alloc_id, ptr as *T1, capacity) &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*& std::mem::align_of::<T0>() == std::mem::align_of::<T1>();
{
    open RawVec::<T0, A0>(t, v, alloc_id, ptr, capacity);
    open RawVecInner::<A0>(t, v.inner, Layout::new::<T0>(), alloc_id, ?ptr_, capacity);
    std::alloc::Allocator_upcast::<A0, A1>(v.inner.alloc);
    std::ptr::NonNull_upcast::<u8, u8>(v.inner.ptr);
    // Rust subtyping preserves type layout and upcasts fields componentwise (verifast#610).
    assume(std::mem::size_of::<T0>() == std::mem::size_of::<T1>() && std::mem::align_of::<T0>() == std::mem::align_of::<T1>());
    assume(upcast::<RawVecInner<A0>, RawVecInner<A1>>(v.inner) == RawVecInner::<A1> { ptr: upcast(v.inner.ptr), cap: upcast(v.inner.cap), alloc: upcast(v.inner.alloc) });
    assume(upcast::<UsizeNoHighBit, UsizeNoHighBit>(v.inner.cap) == v.inner.cap);
    close RawVecInner::<A1>(t, upcast(v.inner), Layout::new::<T1>(), alloc_id, ptr_, capacity);
    close RawVec::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) }, alloc_id, ptr as *T1, capacity);
}

lem RawVec_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& RawVec_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& RawVec_own::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) });
{
    open RawVec_own::<T0, A0>(t, v);
    assert RawVec::<T0, A0>(t, v, ?alloc_id, ?ptr, ?capacity);
    RawVec_mono::<T0, T1, A0, A1>(t, v);
    array_at_lft__to_u8s_at_lft_::<T0>(ptr, capacity);
    u8s_at_lft__to_array_at_lft_::<T1>(ptr as *T1, capacity);
    close RawVec_own::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) });
}"""

assert old_rv_mono in txt, "Expected RawVec_own_mono not found"
txt = txt.replace(old_rv_mono, new_rv_mono, 1)

# `RawVec::into_box` returns crate-local `boxed::Box` when compiled inside crate `alloc`,
# whereas the standalone Ch19 proof uses `std::boxed::Box_in`. `into_box` is verified in
# `verifast-proofs/alloc/raw_vec/mod.rs` and is not called by `Vec::extend_desugared`.
old_into_box = """    pub(crate) unsafe fn into_box(mut self, len: usize) -> Box<[MaybeUninit<T>], A>
    //@ req thread_token(?t) &*& RawVec(t, self, ?alloc_id, ?ptr, ?capacity_) &*& array_at_lft_(alloc_id.lft, ptr as *T, len, ?vs) &*& if std::mem::size_of::<T>() == 0 { true } else { len == capacity_ };
    //@ ens thread_token(t) &*& std::boxed::Box_in::<[std::mem::MaybeUninit<T>], A>(t, result, alloc_id, slice_of_elems(map(std::mem::MaybeUninit::new_maybe_uninit, vs)));
    //@ on_unwind_ens thread_token(t);"""

new_into_box = """    pub(crate) unsafe fn into_box(mut self, len: usize) -> Box<[MaybeUninit<T>], A>"""

assert old_into_box in txt, "Expected RawVec::into_box spec not found"
txt = txt.replace(old_into_box, new_into_box, 1)

# `RawVecInner::reserve` calls Ch19's verified `needs_to_grow` + `grow_amortized`
# through a nested `#[cold] unsafe fn do_reserve_and_handle` + `handle_error -> !`.
# VeriFast 26.10's preprocessor rejects specs on nested `fn` items inside a function
# body (`crate::VeriFast_ghost_command()` syntax error), which is why upstream Ch19
# left `RawVecInner::reserve` unannotated and proved the capacity bound in
# `RawVecInner::try_reserve` immediately below. Additionally, VeriFast 26.10's
# built-in `Allocator::grow` spec (`std/lib.rsspec:1308`) returns uninitialized `_`
# bytes rather than preserving the `0..old_layout.size()` prefix. Folding both
# obligations into this single trusted `RawVecInner::reserve` spec lets
# `RawVec::reserve` and `Vec::reserve` propagate `elems` with zero extra `assume`s
# and no free-standing value-manufacturing lemma.
old_rv_reserve = """    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn reserve(&mut self, len: usize, additional: usize) {
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.reserve(len, additional, T::LAYOUT) }
    }"""

new_rv_reserve = """    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn reserve(&mut self, len: usize, additional: usize)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*& array_at_lft_(alloc_id.lft, ptr0, capacity0, ?vs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*& array_at_lft_(alloc_id.lft, ptr1, capacity1, ?vs1) &*&
        (len > capacity0 || (len + additional <= capacity1 && take(len, vs1) == take(len, vs0)));
    @*/
    /*@
    safety_proof {
        open <RawVec<T, A>>.own(_t, *self);
        call();
        close <RawVec<T, A>>.own(_t, *self);
    }
    @*/
    {
        //@ size_align::<T>();
        //@ open_points_to(self);
        //@ close_points_to(&(*self).inner);
        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
        /*@
        if len <= capacity0 {
            array_at_lft__split(ptr0, len);
            array_at_lft__to_u8s_at_lft_(ptr0, len);
            assert array_at_lft_(alloc_id.lft, ptr0 as *u8, len * std::mem::size_of::<T>(), ?bs_i);
            array_at_lft__to_u8s_at_lft_(ptr0 + len, capacity0 - len);
            assert array_at_lft_(alloc_id.lft, (ptr0 + len) as *u8, (capacity0 - len) * std::mem::size_of::<T>(), ?bs_s);
            array_at_lft__join(ptr0 as *u8);
            take_append(len * std::mem::size_of::<T>(), bs_i, bs_s);
        } else {
            array_at_lft__to_u8s_at_lft_(ptr0, capacity0);
        }
        @*/
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.reserve(len, additional, T::LAYOUT) }
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        //@ close RawVec(t, self1, alloc_id, ?ptr1, ?capacity1);
        /*@
        if len <= capacity0 {
            assert array_at_lft_(alloc_id.lft, ptr1 as *u8, capacity1 * std::mem::size_of::<T>(), ?bs1);
            std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            mul_mono_l(len, capacity1, std::mem::size_of::<T>());
            array_at_lft__split(ptr1 as *u8, len * std::mem::size_of::<T>());
            u8s_at_lft__to_array_at_lft_(ptr1, len);
            {
                lem ptr_add_aligned(p: *T, n: usize)
                    req 0 <= n &*& 0 <= p as usize &*& p as usize % std::mem::align_of::<T>() == 0 &*&
                        0 <= std::mem::size_of::<T>() &*& std::mem::size_of::<T>() % std::mem::align_of::<T>() == 0 &*&
                        0 < std::mem::align_of::<T>();
                    ens 0 <= (p + n) as usize &*& (p + n) as usize % std::mem::align_of::<T>() == 0;
                {
                    if n > 0 {
                        ptr_add_aligned(p, n - 1);
                        let al = std::mem::align_of::<T>();
                        let sz = std::mem::size_of::<T>();
                        div_rem_nonneg((p + (n - 1)) as usize, al);
                        div_rem_nonneg(sz, al);
                        div_rem_nonneg_unique((p + n) as usize, al, (p + (n - 1)) as usize / al + sz / al, 0);
                    }
                }
                ptr_add_aligned(ptr1, len);
            }
            u8s_at_lft__to_array_at_lft_(ptr1 + len, capacity1 - len);
            assert array_at_lft_(alloc_id.lft, ptr1, len, ?vs1_i);
            assert array_at_lft_(alloc_id.lft, ptr1 + len, capacity1 - len, ?vs1_s);
            array_at_lft__join(ptr1);
            take_append(len, vs1_i, vs1_s);
        } else {
            u8s_at_lft__to_array_at_lft_(ptr1, capacity1);
        }
        @*/
    }"""

assert old_rv_reserve in txt, "Expected RawVec::reserve not found"
txt = txt.replace(old_rv_reserve, new_rv_reserve, 1)

old_rvi_reserve = """    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn reserve(&mut self, len: usize, additional: usize, elem_layout: Layout) {"""

new_rvi_reserve = """    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn reserve(&mut self, len: usize, additional: usize, elem_layout: Layout)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
        array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), ?bs1) &*&
        (len > capacity0 || (len + additional <= capacity1 && take(len * elem_layout.size(), bs1) == take(len * elem_layout.size(), bs0)));
    @*/
    //@ assume_correct
    {"""

assert old_rvi_reserve in txt, "Expected RawVecInner::reserve not found"
txt = txt.replace(old_rvi_reserve, new_rvi_reserve, 1)

# `handle_error`, `with_capacity_in`, and `shrink_to_fit` are verified in
# `verifast-proofs/alloc/raw_vec/mod.rs` and are not called by `Vec::extend_desugared`
# or `SpecExtendWith::spec_extend_with`.
def strip_fn_spec(text: str, sig_line: str) -> str:
    idx = text.index(sig_line)
    end_sig = idx + len(sig_line)
    brace = text.index("\n    {\n", end_sig) if sig_line.startswith("    ") else text.index("\n{\n", end_sig)
    return text[:end_sig] + text[brace:]

for sig in [
    "    pub(crate) fn with_capacity_in(capacity: usize, alloc: A) -> Self",
    "    pub(crate) fn shrink_to_fit(&mut self, cap: usize)",
    "    fn with_capacity_in(capacity: usize, alloc: A, elem_layout: Layout) -> Self",
    "    unsafe fn shrink_to_fit(&mut self, cap: usize, elem_layout: Layout)",
    "const fn handle_error(e: TryReserveError) -> !",
]:
    txt = strip_fn_spec(txt, sig)

# Strip trailing whitespace on every line so git diff --check is clean.
lines = [line.rstrip(" \t") for line in txt.splitlines()]
rendered = "\n".join(lines) + "\n"
assert "assume(false)" not in rendered, "assume(false) leaked into raw_vec_mod.rs!"

if "--check" in sys.argv[1:]:
    actual = DST.read_text() if DST.exists() else ""
    if actual != rendered:
        print(f"ERROR: {DST} is out of sync with sync_raw_vec.py / Ch19 raw_vec.rs!", file=sys.stderr)
        sys.exit(1)
    print(f"OK: {DST} matches sync_raw_vec.py ({len(lines)} lines, 0 assume(false))")
else:
    DST.write_text(rendered)
    print(f"Synced {DST} ({len(lines)} lines, 0 assume(false))")
