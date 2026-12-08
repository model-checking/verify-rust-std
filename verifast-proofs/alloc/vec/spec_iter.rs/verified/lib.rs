// verifast_options{skip_specless_fns ignore_unwind_paths}

#![allow(dead_code)]
#![no_std]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![feature(allocator_ext)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(dropck_eyepatch)]
#![feature(specialization)]
#![feature(extend_one)]
#![feature(exact_size_is_empty)]
#![feature(hasher_prefixfree_extras)]
#![feature(try_trait_v2)]
#![feature(optimize_attribute)]
#![feature(temporary_niche_types)]
#![feature(ptr_internals)]
#![feature(ptr_alignment_type)]
#![feature(ptr_cast_slice)]
#![feature(const_closures)]
#![feature(const_result_trait_fn)]
#![feature(sized_type_properties)]
#![feature(std_internals)]
#![feature(const_cmp)]
#![feature(const_convert)]
#![feature(const_destruct)]
#![feature(const_heap)]
#![feature(const_option_ops)]
#![feature(const_trait_impl)]
#![feature(const_try)]
#![feature(panic_internals)]
#![feature(decl_macro)]
#![feature(trusted_len)]
#![feature(trusted_fused)]
#![feature(trusted_random_access)]
#![feature(inplace_iteration)]
#![feature(iter_next_chunk)]
#![feature(iter_advance_by)]
#![feature(array_into_iter_constructors)]
#![feature(maybe_uninit_array_assume_init)]
#![feature(maybe_uninit_uninit_array_transpose)]
#![feature(proc_macro_hygiene)]
#![feature(stmt_expr_attributes)]
#![feature(lang_items)]
#![feature(trivial_clone)]
#![feature(core_intrinsics)]
#![feature(slice_ptr_get)]
#![feature(fmt_arguments_from_str)]

#![stable(feature = "rust1", since = "1.0.0")]

#[stable(feature = "rust1", since = "1.0.0")]
pub mod alloc {
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::alloc::*;
    use core::ptr::NonNull;

    #[stable(feature = "rust1", since = "1.0.0")]
    #[derive(Copy, Clone, Default, Debug)]
    #[lang = "global_alloc_ty"]
    pub struct Global;

    /*@
    pred_ctor Global_val(l: *Global)(;) = *l |-> alloc::Global {};
    pred <Global>.own(t, v) = true;
    pred <Global>.share(k, t, l) = [_]frac_borrow(k, Global_val(l));
    lem Global_drop()
        req Global_own(?_t, ?_v);
        ens true;
    {
        open Global_own(_t, _v);
    }
    lem Global_send(t1: thread_id_t)
        req Global_own(?t0, ?v);
        ens Global_own(t1, v);
    {
        open Global_own(t0, v);
        close Global_own(t1, v);
    }
    lem Global_sync(t1: thread_id_t)
        req [_]Global_share(?k, ?t0, ?l);
        ens [_]Global_share(k, t1, l);
    {
        open Global_share(k, t0, l);
        close Global_share(k, t1, l);
        leak Global_share(k, t1, l);
    }
    lem Global_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Global)
        req lifetime_inclusion(k1, k) == true &*& [_]Global_share(k, t, l);
        ens [_]Global_share(k1, t, l);
    {
        open Global_share(k, t, l);
        frac_borrow_mono(k, k1, Global_val(l));
        close Global_share(k1, t, l);
        leak Global_share(k1, t, l);
    }
    lem Global_share_full(k: lifetime_t, t: thread_id_t, l: *Global)
        req atomic_mask(MaskTop) &*& full_borrow(k, Global_full_borrow_content(t, l)) &*& [?q]lifetime_token(k);
        ens atomic_mask(MaskTop) &*& [_]Global_share(k, t, l) &*& [q]lifetime_token(k);
    {
        let klong = open_full_borrow_strong_m(k, Global_full_borrow_content(t, l), q);
        open Global_full_borrow_content(t, l)();
        assert *l |-> ?v;
        open Global_own(t, v);
        close Global_val(l)();
        {
            pred Ctx() = true;
            produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, Global_val(l), klong, Global_full_borrow_content(t, l))() {
                open Ctx();
                open Global_val(l)();
                close Global_own(t, alloc::Global {});
                close Global_full_borrow_content(t, l)();
            } {
                close Ctx();
                close_full_borrow_strong_m(klong, Global_full_borrow_content(t, l), Global_val(l));
                full_borrow_into_frac_m(klong, Global_val(l));
                frac_borrow_mono(klong, k, Global_val(l));
            }
        }
        close Global_share(k, t, l);
        leak Global_share(k, t, l);
    }
    lem init_ref_Global(p: *Global)
        req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Global_share(?k, ?t, x) &*& [?q]lifetime_token(k);
        ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Global_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
    {
        open Global_share(k, t, x);
        let klong = open_frac_borrow_strong_m(k, Global_val(x), q);
        open [?f]Global_val(x)();
        init_ref_readonly(p, 1/2);
        {
            pred Ctx() = ref_readonly_end_token(p, x, f/2) &*& [f/2](*x |-> alloc::Global {}) &*& [1 - f/2]ref_initialized(p);
            produce_lem_ptr_chunk frac_borrow_convert_strong(Ctx, scaledp(f/2, sep_(ref_initialized_(p), Global_val(p))), klong, f, Global_val(x))() {
                open scaledp(f/2, sep_(ref_initialized_(p), Global_val(p)))();
                open sep_(ref_initialized_(p), Global_val(p))();
                open ref_initialized_::<Global>(p)();
                open Global_val(p)();
                open Ctx();
                end_ref_readonly(p);
                close [f]Global_val(x)();
            } {
                close Ctx();
                close [f/2]ref_initialized_::<Global>(p)();
                close [f/2]Global_val(p)();
                close [f/2]sep_(ref_initialized_(p), Global_val(p))();
                close scaledp(f/2, sep_(ref_initialized_(p), Global_val(p)))();
                close_frac_borrow_strong_m();
                full_borrow_mono(klong, k, scaledp(f/2, sep_(ref_initialized_(p), Global_val(p))));
                full_borrow_into_frac_m(k, scaledp(f/2, sep_(ref_initialized_(p), Global_val(p))));
                frac_borrow_implies_scaled(k, f/2, sep_(ref_initialized_(p), Global_val(p)));
                frac_borrow_split(k, ref_initialized_(p), Global_val(p));
            }
        }
        close Global_share(k, t, p);
        leak Global_share(k, t, p);
    }
    @*/

    #[stable(feature = "rust1", since = "1.0.0")]
    unsafe impl Allocator for Global {
        fn allocate(&self, _layout: Layout) -> Result<NonNull<[u8]>, AllocError> { loop {} }
        unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) { loop {} }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_alloc_error", issue = "none")]
    pub const fn handle_alloc_error(_layout: Layout) -> !
    //@ req true;
    //@ ens false;
    { loop { /*@ inv true; @*/ } }
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod boxed {
    use core::ptr::Unique;
    use crate::alloc::{Allocator, Global};

    /*@
    pred Box_in<T, A>(t: thread_id_t, self: Box<T, A>, alloc_id: std::alloc::alloc_id_t, value: T);
    @*/

    #[stable(feature = "rust1", since = "1.0.0")]
    #[lang = "owned_box"]
    pub struct Box<T: ?Sized, #[stable(feature = "rust1", since = "1.0.0")] A: Allocator = Global>(Unique<T>, A);

    impl<T: ?Sized, A: Allocator> Box<T, A> {
        #[stable(feature = "rust1", since = "1.0.0")]
        pub unsafe fn from_raw_in(_raw: *mut T, _alloc: A) -> Self
        /*@
        req std::alloc::Allocator(?t, _alloc, ?alloc_id) &*&
            points_to_at_lft(alloc_id.lft, _raw, ?value) &*&
            if std::mem::size_of_val(_raw) == 0 {
                true
            } else {
                std::alloc::alloc_block_in(alloc_id, _raw as *u8, std::alloc::Layout::for_value(_raw))
            };
        @*/
        //@ ens Box_in::<T, A>(t, result, alloc_id, value);
        //@ on_unwind_ens false;
        //@ assume_correct
        { loop {} }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod collections {
    use core::marker::PhantomData;
    use crate::alloc::{Allocator, Global, Layout};

    #[stable(feature = "rust1", since = "1.0.0")]
    #[derive(Copy, Clone, PartialEq, Eq, Debug)]
    pub struct TryReserveError {
        kind: TryReserveErrorKind,
    }

    /*@
    pred_ctor TryReserveError_val(l: *TryReserveError, v: TryReserveError)(;) = *l |-> v;
    pred <TryReserveError>.own(t, v) = <TryReserveErrorKind>.own(t, v.kind);
    pred <TryReserveError>.share(k, t, l) = [_]exists::<TryReserveError>(?v) &*& [_]frac_borrow(k, TryReserveError_val(l, v));
    lem TryReserveError_drop()
        req TryReserveError_own(?_t, ?_v);
        ens <TryReserveErrorKind>.own(_t, _v.kind);
    {
        open TryReserveError_own(_t, _v);
    }
    lem TryReserveError_send(t1: thread_id_t)
        req TryReserveError_own(?t0, ?v);
        ens TryReserveError_own(t1, v);
    {
        open TryReserveError_own(t0, v);
        open TryReserveErrorKind_own(t0, v.kind); match v.kind { TryReserveErrorKind::CapacityOverflow => {} TryReserveErrorKind::AllocError(layout, non_exhaustive) => { leak std::alloc::Layout_own(t0, layout); std::alloc::close_Layout_own(t1, layout); tuple_0_eq(non_exhaustive); open_tuple_0_own(t0); close_tuple_0_own(t1); } } close TryReserveErrorKind_own(t1, v.kind);
        close TryReserveError_own(t1, v);
    }
    lem TryReserveError_sync(t1: thread_id_t)
        req [_]TryReserveError_share(?k, ?t0, ?l);
        ens [_]TryReserveError_share(k, t1, l);
    {
        open TryReserveError_share(k, t0, l);
        close TryReserveError_share(k, t1, l);
        leak TryReserveError_share(k, t1, l);
    }
    lem TryReserveError_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *TryReserveError)
        req lifetime_inclusion(k1, k) == true &*& [_]TryReserveError_share(k, t, l);
        ens [_]TryReserveError_share(k1, t, l);
    {
        open TryReserveError_share(k, t, l);
        assert [_]exists::<TryReserveError>(?v);
        frac_borrow_mono(k, k1, TryReserveError_val(l, v));
        close TryReserveError_share(k1, t, l);
        leak TryReserveError_share(k1, t, l);
    }
    lem TryReserveError_share_full(k: lifetime_t, t: thread_id_t, l: *TryReserveError)
        req atomic_mask(MaskTop) &*& full_borrow(k, TryReserveError_full_borrow_content(t, l)) &*& [?q]lifetime_token(k);
        ens atomic_mask(MaskTop) &*& [_]TryReserveError_share(k, t, l) &*& [q]lifetime_token(k);
    {
        let klong = open_full_borrow_strong_m(k, TryReserveError_full_borrow_content(t, l), q);
        open TryReserveError_full_borrow_content(t, l)();
        assert *l |-> ?v;
        open TryReserveError_own(t, v);
        close TryReserveError_val(l, v)();
        {
            pred Ctx() = <TryReserveErrorKind>.own(t, v.kind);
            produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, TryReserveError_val(l, v), klong, TryReserveError_full_borrow_content(t, l))() {
                open Ctx();
                open TryReserveError_val(l, v)();
                close TryReserveError_own(t, v);
                close TryReserveError_full_borrow_content(t, l)();
            } {
                close Ctx();
                close_full_borrow_strong_m(klong, TryReserveError_full_borrow_content(t, l), TryReserveError_val(l, v));
                full_borrow_into_frac_m(klong, TryReserveError_val(l, v));
                frac_borrow_mono(klong, k, TryReserveError_val(l, v));
            }
        }
        close exists::<TryReserveError>(v);
        leak exists::<TryReserveError>(v);
        close TryReserveError_share(k, t, l);
        leak TryReserveError_share(k, t, l);
    }
    lem init_ref_TryReserveError(p: *TryReserveError)
        req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]TryReserveError_share(?k, ?t, x) &*& [?q]lifetime_token(k);
        ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]TryReserveError_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
    {
        open TryReserveError_share(k, t, x);
        assert [_]exists::<TryReserveError>(?v);
        let klong = open_frac_borrow_strong_m(k, TryReserveError_val(x, v), q);
        open [?f]TryReserveError_val(x, v)();
        init_ref_readonly(p, 1/2);
        {
            pred Ctx() = ref_readonly_end_token(p, x, f/2) &*& [f/2](*x |-> v) &*& [1 - f/2]ref_initialized(p);
            produce_lem_ptr_chunk frac_borrow_convert_strong(Ctx, scaledp(f/2, sep_(ref_initialized_(p), TryReserveError_val(p, v))), klong, f, TryReserveError_val(x, v))() {
                open scaledp(f/2, sep_(ref_initialized_(p), TryReserveError_val(p, v)))();
                open sep_(ref_initialized_(p), TryReserveError_val(p, v))();
                open ref_initialized_::<TryReserveError>(p)();
                open TryReserveError_val(p, v)();
                open Ctx();
                end_ref_readonly(p);
                close [f]TryReserveError_val(x, v)();
            } {
                close Ctx();
                close [f/2]ref_initialized_::<TryReserveError>(p)();
                close [f/2]TryReserveError_val(p, v)();
                close [f/2]sep_(ref_initialized_(p), TryReserveError_val(p, v))();
                close scaledp(f/2, sep_(ref_initialized_(p), TryReserveError_val(p, v)))();
                close_frac_borrow_strong_m();
                full_borrow_mono(klong, k, scaledp(f/2, sep_(ref_initialized_(p), TryReserveError_val(p, v))));
                full_borrow_into_frac_m(k, scaledp(f/2, sep_(ref_initialized_(p), TryReserveError_val(p, v))));
                frac_borrow_implies_scaled(k, f/2, sep_(ref_initialized_(p), TryReserveError_val(p, v)));
                frac_borrow_split(k, ref_initialized_(p), TryReserveError_val(p, v));
            }
        }
        close TryReserveError_share(k, t, p);
        leak TryReserveError_share(k, t, p);
    }
    @*/

    impl TryReserveError {
        #[stable(feature = "rust1", since = "1.0.0")]
        #[rustc_const_unstable(feature = "const_try_reserve", issue = "none")]
        pub(crate) const fn kind(&self) -> TryReserveErrorKind
        //@ req [?f](*self |-> ?err);
        //@ ens [f](*self |-> err) &*& result == err.kind;
        /*@
        safety_proof {
            open <TryReserveError>.share(?k, _t, self);
            assert [?q]lifetime_token(k);
            assert [_]exists::<TryReserveError>(?v);
            open_frac_borrow(k, TryReserveError_val(self, v), q);
            open [?f]TryReserveError_val(self, v)();
            call();
            close [f]TryReserveError_val(self, v)();
            close_frac_borrow(f, TryReserveError_val(self, v));
            match v.kind {
                TryReserveErrorKind::CapacityOverflow => {}
                TryReserveErrorKind::AllocError(layout, ne) => {
                    std::alloc::close_Layout_own(_t, layout);
                    tuple_0_eq(ne);
                    close_tuple_0_own(_t);
                }
            }
            close TryReserveErrorKind_own(_t, v.kind);
        }
        @*/
        {
            self.kind
        }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[derive(Copy, Clone, PartialEq, Eq, Debug)]
    pub enum TryReserveErrorKind {
        CapacityOverflow,
        AllocError { layout: Layout, non_exhaustive: () },
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_convert", issue = "143773")]
    const impl From<TryReserveErrorKind> for TryReserveError {
        fn from(kind: TryReserveErrorKind) -> Self
        //@ req thread_token(?t) &*& <TryReserveErrorKind>.own(t, kind);
        //@ ens thread_token(t) &*& <TryReserveError>.own(t, result);
        { let r = Self { kind }; /*@ close <TryReserveError>.own(t, r); @*/ r }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    pub struct VecDeque<T, #[stable(feature = "rust1", since = "1.0.0")] A: Allocator = Global>(PhantomData<(T, A)>);

    impl<T, A: Allocator> VecDeque<T, A> {
        #[stable(feature = "rust1", since = "1.0.0")]
        pub(crate) unsafe fn from_contiguous_raw_parts_in(
            _ptr: *mut T,
            _initialized: core::ops::Range<usize>,
            _cap: usize,
            _alloc: A,
        ) -> Self
        /*@
        req thread_token(?t) &*&
            std::alloc::Allocator(t, _alloc, ?alloc_id) &*&
            _ptr != 0 &*&
            _ptr as usize % std::mem::align_of::<T>() == 0 &*&
            pointer_within_limits(_ptr) == true &*&
            0 <= _initialized.start &*&
            _initialized.start <= _initialized.end &*&
            _initialized.end <= _cap &*&
            ((_initialized.start == 0 && _cap == 0) || _initialized.start < _cap) &*&
            if std::mem::size_of::<T>() == 0 {
                array_at_lft(alloc_id.lft, _ptr, _initialized.end - _initialized.start, ?elems) &*&
                foreach(elems, own::<T>(t))
            } else {
                _cap * std::mem::size_of::<T>() <= isize::MAX &*&
                (if _cap == 0 {
                    true
                } else {
                    std::alloc::Layout::new::<T>().repeat(_cap) == some(pair(?allocLayout, ?stride)) &*&
                    std::alloc::alloc_block_in(alloc_id, _ptr as *u8, allocLayout)
                }) &*&
                array_at_lft_(alloc_id.lft, _ptr, _initialized.start, _) &*&
                array_at_lft(alloc_id.lft, _ptr + _initialized.start, _initialized.end - _initialized.start, ?elems) &*&
                foreach(elems, own::<T>(t)) &*&
                array_at_lft_(alloc_id.lft, _ptr + _initialized.end, _cap - _initialized.end, _)
            };
        @*/
        //@ ens thread_token(t) &*& <VecDeque<T, A>>.own(t, result);
        //@ on_unwind_ens false;
        //@ assume_correct
        { loop {} }
    }
}

impl<T> [T] {
    #[rustc_allow_incoherent_impl]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn to_vec_in<A: crate::alloc::Allocator>(&self, _alloc: A) -> crate::Vec<T, A>
    where
        T: Clone,
    {
        loop {}
    }
}

pub mod raw_vec;
#[stable(feature = "rust1", since = "1.0.0")]
pub mod into_iter;
mod spec_extend;
mod spec_from_iter;
mod spec_from_iter_nested;

use core::intrinsics;
use core::iter;
use core::mem::SizedTypeProperties;
use core::ptr::{self, NonNull};
use crate::alloc::{Allocator, Global};
use crate::raw_vec::RawVec;

#[stable(feature = "rust1", since = "1.0.0")]
pub use self::into_iter::IntoIter;
use self::spec_extend::SpecExtend;
use self::spec_from_iter::SpecFromIter;
use self::spec_from_iter_nested::SpecFromIterNested;

//@ use alloc::Global;
//@ use std::alloc::{Allocator, Layout, alloc_block_in, alloc_id_t};
//@ use raw_vec::{RawVec, RawVecInner, RawVec_inv, RawVec_inv2, RawVec_own, RawVec_send_, RawVec_sync_, RawVec_to_own, RawVec_share_, RawVec_share__mono, RawVec_share_full_, RawVec_full_borrow, close_RawVec_full_borrow, close_RawVec_full_borrow_content_, open_RawVec_full_borrow_content_, share_RawVec, end_share_RawVec, init_ref_RawVec_, init_ref_RawVec_m, RawVec_full_borrow_content_};
//@ use trivial_clone_ext::{is_TrivialClone, trivial_clone_slice_frac};

#[stable(feature = "rust1", since = "1.0.0")]
pub(crate) unsafe trait AsVecIntoIter {
    type Item;
    fn as_into_iter(&mut self) -> &mut IntoIter<Self::Item>;
}

#[stable(feature = "rust1", since = "1.0.0")]
pub struct Vec<T, #[stable(feature = "rust1", since = "1.0.0")] A: Allocator = Global> {
    buf: RawVec<T, A>,
    len: usize,
}

/*@

pred Vec_parts<T, A>(t: thread_id_t, v: Vec<T, A>, alloc_id: std::alloc::alloc_id_t, ptr: *T, cap: usize, elems: list<T>) =
    RawVec(t, v.buf, alloc_id, ptr, cap) &*&
    0 <= v.len &*& v.len <= cap &*& cap <= usize::MAX &*&
    cap * std::mem::size_of::<T>() <= isize::MAX &*&
    0 <= ptr as usize &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
    array_at_lft(alloc_id.lft, ptr, v.len, elems) &*& foreach(elems, own::<T>(t)) &*&
    array_at_lft_(alloc_id.lft, ptr + v.len, cap - v.len, _);

pred TrivialClone_slice_pre<T>(k: lifetime_t, t: thread_id_t, s: *[T]) =
    is_TrivialClone(typeid(T)) == true &*& [_](<[T]>.share(k, t, s));

pred<T, A> <Vec<T, A>>.own(t, v) =
    Vec_parts::<T, A>(t, v, ?alloc_id, ?ptr, ?cap, ?elems);

pred_ctor Vec_len_val<T, A>(l: *Vec<T, A>, len: usize)(;) =
    (*l).len |-> len &*& struct_Vec_padding::<T, A>(l);

pred<T, A> <Vec<T, A>>.share(k, t, l) =
    pointer_within_limits(&(*l).buf) == true &*&
    [_]RawVec_share_(k, t, &(*l).buf, ?alloc_id, ?ptr, ?cap) &*&
    [_]exists::<usize>(?len) &*&
    len <= std::mem::MAX_SLICE_LEN::<T>() &*&
    [_]frac_borrow(k, Vec_len_val::<T, A>(l, len));

lem len_le_max_slice_len<T>(len: usize, cap: usize)
    req 0 <= len &*& len <= cap &*& cap <= usize::MAX &*& cap * std::mem::size_of::<T>() <= isize::MAX;
    ens len <= std::mem::MAX_SLICE_LEN::<T>();
{
    std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
    std::mem::MAX_SLICE_LEN_def::<T>();
    let sz = std::mem::size_of::<T>();
    if sz != 0 {
        mul_mono_l(len, cap, sz);
        div_rem_nonneg(isize::MAX, sz);
        let q = isize::MAX / sz;
        if len > q {
            mul_mono_l(q + 1, len, sz);
        }
    }
}

lem take_take_le<T>(n1: i32, n2: i32, xs: list<T>)
    req 0 <= n1 &*& n1 <= n2;
    ens take(n1, take(n2, xs)) == take(n1, xs);
{
    match xs {
        nil => {}
        cons(h, tl) => {
            if n1 > 0 {
                take_take_le(n1 - 1, n2 - 1, tl);
            }
        }
    }
}

lem take_append_exact<T>(xs: list<T>, ys: list<T>)
    req true;
    ens take(length(xs), append(xs, ys)) == xs;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            take_append_exact(tl, ys);
        }
    }
}

lem drop_append_exact<T>(xs: list<T>, ys: list<T>)
    req true;
    ens drop(length(xs), append(xs, ys)) == ys;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            drop_append_exact(tl, ys);
        }
    }
}

lem Vec_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Vec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        lifetime_inclusion(k1, k) == true &*& [_]Vec_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]Vec_share::<T, A>(k1, t, l);
{
    open Vec_share::<T, A>(k, t, l);
    RawVec_share__mono::<T, A>(k, k1, t, &(*l).buf);
    assert [_]exists::<usize>(?len);
    frac_borrow_mono(k, k1, Vec_len_val::<T, A>(l, len));
    close exists::<usize>(len);
    leak exists::<usize>(len);
    close Vec_share::<T, A>(k1, t, l);
    leak Vec_share::<T, A>(k1, t, l);
}

lem Vec_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *Vec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, Vec_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        [_]Vec_share::<T, A>(k, t, l) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong_m(k, Vec_full_borrow_content::<T, A>(t, l), q);
    open Vec_full_borrow_content::<T, A>(t, l)();
    assert *l |-> ?v;
    open_points_to(l);
    close_points_to(&(*l).buf);
    points_to_limits(&(*l).buf);
    open <Vec<T, A>>.own(t, v);
    open Vec_parts::<T, A>(t, v, ?alloc_id, ?ptr, ?cap, ?elems);
    let len = v.len;
    len_le_max_slice_len::<T>(len, cap);
    assert array_at_lft_(alloc_id.lft, ptr + len, cap - len, ?spare);
    close_RawVec_full_borrow_content_(t, &(*l).buf, alloc_id, ptr, cap);
    close Vec_len_val::<T, A>(l, len)();
    close sep(
        RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap),
        Vec_len_val::<T, A>(l, len)
    )();
    {
        pred Ctx() =
            0 <= len &*& len <= cap &*&
            cap * std::mem::size_of::<T>() <= isize::MAX &*&
            0 <= ptr as usize &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
            array_at_lft(alloc_id.lft, ptr, len, elems) &*& foreach(elems, own::<T>(t)) &*&
            array_at_lft_(alloc_id.lft, ptr + len, cap - len, spare);
        produce_lem_ptr_chunk full_borrow_convert_strong(
            Ctx,
            sep(
                RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap),
                Vec_len_val::<T, A>(l, len)
            ),
            klong,
            Vec_full_borrow_content::<T, A>(t, l)
        )() {
            open Ctx();
            open sep(
                RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap),
                Vec_len_val::<T, A>(l, len)
            )();
            open_RawVec_full_borrow_content_(t, &(*l).buf, alloc_id, ptr, cap);
            open Vec_len_val::<T, A>(l, len)();
            assert (*l).buf |-> ?buf1;
            close Vec_parts::<T, A>(t, Vec::<T, A> { buf: buf1, len }, alloc_id, ptr, cap, elems);
            close <Vec<T, A>>.own(t, Vec::<T, A> { buf: buf1, len });
            close Vec_full_borrow_content::<T, A>(t, l)();
        } {
            close Ctx();
            close_full_borrow_strong_m(
                klong,
                Vec_full_borrow_content::<T, A>(t, l),
                sep(
                    RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap),
                    Vec_len_val::<T, A>(l, len)
                )
            );
            full_borrow_split_m(
                klong,
                RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap),
                Vec_len_val::<T, A>(l, len)
            );
            full_borrow_mono(klong, k, RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap));
            close_RawVec_full_borrow(k, t, &(*l).buf, alloc_id, ptr, cap);
            RawVec_share_full_::<T, A>(k, &(*l).buf);
            full_borrow_into_frac_m(klong, Vec_len_val::<T, A>(l, len));
            frac_borrow_mono(klong, k, Vec_len_val::<T, A>(l, len));
        }
    }
    close exists::<usize>(len);
    leak exists::<usize>(len);
    close Vec_share::<T, A>(k, t, l);
    leak Vec_share::<T, A>(k, t, l);
}

lem Vec_drop<T, A>()
    req Vec_own::<T, A>(?_t, ?_v);
    ens <RawVec<T, A>>.own(_t, _v.buf);
{
    open <Vec<T, A>>.own(_t, _v);
    open Vec_parts::<T, A>(_t, _v, ?alloc_id, ?ptr, ?cap, ?elems);
    leak foreach(_, own::<T>(_t));
    array_at_lft_to_array_at_lft_(ptr);
    array_at_lft__join(ptr);
    RawVec_to_own(_v.buf);
}

lem foreach_own_send_lib<T>(t0: thread_id_t, t1: thread_id_t)
    req foreach(?xs, own::<T>(t0)) &*& type_interp::<T>() &*& is_Send(typeid(T)) == true;
    ens foreach(xs, own::<T>(t1)) &*& type_interp::<T>();
{
    open foreach(xs, own::<T>(t0));
    match xs {
        nil => {}
        cons(x, xs0) => {
            open own::<T>(t0)(x);
            Send::send::<T>(t0, t1, x);
            close own::<T>(t1)(x);
            foreach_own_send_lib::<T>(t0, t1);
        }
    }
    close foreach(xs, own::<T>(t1));
}

lem Vec_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Send(typeid(Vec<T, A>)) == true &*&
        Vec_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*&
        Vec_own::<T, A>(t1, v);
{
    open <Vec<T, A>>.own(t0, v);
    open Vec_parts::<T, A>(t0, v, ?alloc_id, ?ptr, ?cap, ?elems);
    assume(is_Send(typeid(T)) == true && is_Send(typeid(A)) == true);
    RawVec_send_::<T, A>(t1);
    foreach_own_send_lib::<T>(t0, t1);
    close Vec_parts::<T, A>(t1, v, alloc_id, ptr, cap, elems);
    close <Vec<T, A>>.own(t1, v);
}

lem Vec_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Sync(typeid(Vec<T, A>)) == true &*&
        [_]Vec_share::<T, A>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*&
        [_]Vec_share::<T, A>(k, t1, l);
{
    open Vec_share::<T, A>(k, t0, l);
    assume(is_Sync(typeid(RawVec<T, A>)) == true);
    RawVec_sync_::<T, A>(t1);
    close Vec_share::<T, A>(k, t1, l);
    leak Vec_share::<T, A>(k, t1, l);
}

lem vec_array_at_lft_own_mono<T0, T1>(t: thread_id_t, k: lifetime_t, p: *T0, n: usize)
    req array_at_lft::<T0>(k, p, n, ?elems) &*& foreach(elems, own::<T0>(t)) &*&
        type_interp::<T0>() &*& type_interp::<T1>() &*&
        is_subtype_of::<T0, T1>() == true &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>();
    ens array_at_lft::<T1>(k, p as *T1, n, ?elems1) &*& foreach(elems1, own::<T1>(t)) &*&
        type_interp::<T0>() &*& type_interp::<T1>();
{
    open array_at_lft::<T0>(k, p, n, elems);
    open foreach(elems, own::<T0>(t));
    match elems {
        nil => {
            close array_at_lft::<T1>(k, p as *T1, 0, nil);
            close foreach(nil, own::<T1>(t));
        }
        cons(x, xs0) => {
            open points_to_at_lft::<T0>(k, p, x);
            to_u8s__at_lft::<T0>(p);
            assert array_at_lft_(k, p as *u8, std::mem::size_of::<T0>(), ?bs);
            from_u8s__at_lft::<T1>(p as *T1);
            let x1 = upcast::<T0, T1>(x);
            assume(of_u8s_::<T1>(bs) == some(x1));
            close points_to_at_lft::<T1>(k, p as *T1, x1);
            open own::<T0>(t)(x);
            own_mono::<T0, T1>(t, x);
            close own::<T1>(t)(x1);
            vec_array_at_lft_own_mono::<T0, T1>(t, k, p + 1, n - 1);
            assert array_at_lft::<T1>(k, (p + 1) as *T1, n - 1, ?xs1);
            assert ((p + 1) as *T1) == ((p as *T1) + 1);
            close array_at_lft::<T1>(k, p as *T1, n, cons(x1, xs1));
            close foreach(cons(x1, xs1), own::<T1>(t));
        }
    }
}

lem Vec_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        Vec_own::<T0, A0>(?t, ?v) &*&
        is_subtype_of::<T0, T1>() == true &*&
        is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        Vec_own::<T1, A1>(t, Vec::<T1, A1> {
            buf: upcast(v.buf),
            len: upcast(v.len),
        });
{
    open <Vec<T0, A0>>.own(t, v);
    open Vec_parts::<T0, A0>(t, v, ?alloc_id, ?ptr, ?cap, ?elems);
    open RawVec(t, v.buf, alloc_id, ptr, cap);
    open RawVecInner(t, v.buf.inner, std::alloc::Layout::new::<T0>(), alloc_id, ?ptr_, cap);
    std::alloc::Allocator_upcast::<A0, A1>(v.buf.inner.alloc);
    let buf1 = upcast::<RawVec<T0, A0>, RawVec<T1, A1>>(v.buf);
    assume(
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>() &&
        std::alloc::Layout::new::<T0>() == std::alloc::Layout::new::<T1>() &&
        upcast::<usize, usize>(v.len) == v.len &&
        buf1.inner.ptr == v.buf.inner.ptr &&
        buf1.inner.cap == v.buf.inner.cap &&
        buf1.inner.alloc == upcast::<A0, A1>(v.buf.inner.alloc)
    );
    close RawVecInner::<A1>(t, buf1.inner, std::alloc::Layout::new::<T1>(), alloc_id, ptr_, cap);
    close RawVec::<T1, A1>(t, buf1, alloc_id, ptr as *T1, cap);
    vec_array_at_lft_own_mono::<T0, T1>(t, alloc_id.lft, ptr, v.len);
    array_at_lft__to_u8s_at_lft_::<T0>(ptr + v.len, cap - v.len);
    assert ((ptr + v.len) as *u8) == (((ptr as *T1) + v.len) as *u8);
    u8s_at_lft__to_array_at_lft_::<T1>((ptr as *T1) + v.len, cap - v.len);
    close Vec_parts::<T1, A1>(t, Vec::<T1, A1> { buf: buf1, len: upcast(v.len) }, alloc_id, ptr as *T1, cap, _);
    close <Vec<T1, A1>>.own(t, Vec::<T1, A1> {
        buf: buf1,
        len: upcast(v.len),
    });
}

lem init_ref_Vec<T, A>(p: *Vec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*&
        ref_init_perm(p, ?x) &*& [_]Vec_share::<T, A>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*&
        [q]lifetime_token(k) &*& [_]Vec_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open <Vec<T, A>>.share(k, t, x);
    assert [_]exists::<usize>(?len);
    open_ref_init_perm_Vec(p);
    init_ref_RawVec_m::<T, A>(&(*p).buf);
    frac_borrow_sep(k, Vec_len_val::<T, A>(x, len), ref_initialized_(&(*p).buf));
    let klong = open_frac_borrow_strong_m(k, sep_(Vec_len_val::<T, A>(x, len), ref_initialized_(&(*p).buf)), q);
    open [?f]sep_(Vec_len_val::<T, A>(x, len), ref_initialized_(&(*p).buf))();
    open [f]Vec_len_val::<T, A>(x, len)();
    open [f]ref_initialized_::<RawVec<T, A>>(&(*p).buf)();
    init_ref_readonly(&(*p).len, 1/2);
    init_ref_padding_Vec(p, 1/2);
    {
        pred P() = ref_padding_initialized(p);
        close [1 - f/2]P();
        close_ref_initialized_Vec(p);
        open P();
    }
    {
        pred Ctx() =
            [f/2]ref_initialized(&(*p).buf) &*&
            ref_padding_end_token(p, x, f/2) &*& [f/2]struct_Vec_padding::<T, A>(x) &*& [1 - f/2]ref_padding_initialized(p) &*&
            ref_readonly_end_token(&(*p).len, &(*x).len, f/2) &*& [f/2]((*x).len |-> len) &*& [1 - f/2]ref_initialized(&(*p).len);
        produce_lem_ptr_chunk frac_borrow_convert_strong(
            Ctx,
            scaledp(f/2, sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len))),
            klong,
            f,
            sep_(Vec_len_val::<T, A>(x, len), ref_initialized_(&(*p).buf))
        )() {
            open scaledp(f/2, sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len)))();
            open sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len))();
            open ref_initialized_::<Vec<T, A>>(p)();
            open Vec_len_val::<T, A>(p, len)();
            open_ref_initialized_Vec(p);
            open Ctx();
            end_ref_readonly(&(*p).len);
            end_ref_padding_Vec(p);
            close [f]Vec_len_val::<T, A>(x, len)();
            close [f]ref_initialized_::<RawVec<T, A>>(&(*p).buf)();
            close [f]sep_(Vec_len_val::<T, A>(x, len), ref_initialized_(&(*p).buf))();
        } {
            close Ctx();
            close [f/2]ref_initialized_::<Vec<T, A>>(p)();
            close [f/2]Vec_len_val::<T, A>(p, len)();
            close [f/2]sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len))();
            close scaledp(f/2, sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len)))();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, scaledp(f/2, sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len))));
            full_borrow_into_frac_m(k, scaledp(f/2, sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len))));
            frac_borrow_implies_scaled(k, f/2, sep_(ref_initialized_(p), Vec_len_val::<T, A>(p, len)));
            frac_borrow_split(k, ref_initialized_(p), Vec_len_val::<T, A>(p, len));
        }
    }
    assert pointer_within_limits(ref_origin(&(*x).buf)) == true;
    close exists::<usize>(len);
    leak exists::<usize>(len);
    close Vec_share::<T, A>(k, t, p);
    leak Vec_share::<T, A>(k, t, p);
}

@*/

impl<T> Vec<T> {
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_new", since = "1.39.0")]
    pub const fn new() -> Self
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& <Vec<T, Global>>.own(t, result);
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        let r = Vec { buf: RawVec::new(), len: 0 };
        /*@ {
        assert RawVec(t, ?rbuf, ?alloc_id, ?ptr, ?cap);
        RawVec_inv::<T, Global>();
        close array_at_lft::<T>(alloc_id.lft, ptr, 0, nil);
        close foreach(nil, own::<T>(t));
        close Vec_parts::<T, Global>(t, r, alloc_id, ptr, cap, nil);
        close <Vec<T, Global>>.own(t, r);
        } @*/
        r
    }

    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn with_capacity(capacity: usize) -> Self
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& Vec_parts::<T, Global>(t, result, ?alloc_id, ?ptr, ?cap, nil) &*& result.len == 0 &*& capacity <= cap;
    /*@
    safety_proof {
        let r = call();
        close <Vec<T, Global>>.own(_t, r);
    }
    @*/
    {
        //@ close <alloc::Global>.own(t, alloc::Global {});
        //@ std::alloc::open_Allocator_own::<alloc::Global>(alloc::Global {});
        Self::with_capacity_in(capacity, Global)
    }

    #[inline]
    #[stable(feature = "box_vec_non_null", since = "1.99.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub const unsafe fn from_parts(ptr: NonNull<T>, length: usize, capacity: usize) -> Self
    /*@
    req thread_token(?t) &*&
        Allocator(t, alloc::Global {}, ?alloc_id) &*&
        0 <= length &*& length <= capacity &*&
        capacity * std::mem::size_of::<T>() <= isize::MAX &*&
        ptr.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
        (if capacity * std::mem::size_of::<T>() == 0 {
            true
        } else {
            Layout::new::<T>().repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
            alloc_block_in(alloc_id, ptr.as_ptr() as *u8, allocLayout)
        }) &*&
        array_at_lft(alloc_id.lft, ptr.as_ptr(), length, ?elems) &*& foreach(elems, own::<T>(t)) &*&
        (if std::mem::size_of::<T>() == 0 {
            true
        } else {
            array_at_lft_(alloc_id.lft, ptr.as_ptr() + length, capacity - length, _)
        });
    @*/
    //@ ens thread_token(t) &*& <Vec<T, Global>>.own(t, result);
    {
        unsafe { Self::from_parts_in(ptr, length, capacity, Global) }
    }
}

impl<T, A: Allocator> Vec<T, A> {
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub const fn new_in(alloc: A) -> Self
    //@ req thread_token(?t) &*& Allocator(t, alloc, ?alloc_id);
    //@ ens thread_token(t) &*& <Vec<T, A>>.own(t, result);
    /*@
    safety_proof {
        std::alloc::open_Allocator_own(alloc);
        call();
    }
    @*/
    {
        let r = Vec { buf: RawVec::new_in(alloc), len: 0 };
        /*@ {
        assert RawVec(t, ?rbuf, alloc_id, ?ptr, ?cap);
        RawVec_inv::<T, A>();
        close array_at_lft::<T>(alloc_id.lft, ptr, 0, nil);
        close foreach(nil, own::<T>(t));
        close Vec_parts::<T, A>(t, r, alloc_id, ptr, cap, nil);
        close <Vec<T, A>>.own(t, r);
        } @*/
        r
    }

    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn with_capacity_in(capacity: usize, alloc: A) -> Self
    //@ req thread_token(?t) &*& t == currentThread &*& Allocator(t, alloc, ?alloc_id);
    //@ ens thread_token(t) &*& Vec_parts::<T, A>(t, result, alloc_id, ?ptr, ?cap, nil) &*& result.len == 0 &*& capacity <= cap;
    /*@
    safety_proof {
        std::alloc::open_Allocator_own(alloc);
        let r = call();
        close <Vec<T, A>>.own(_t, r);
    }
    @*/
    {
        let r = Vec { buf: RawVec::with_capacity_in(capacity, alloc), len: 0 };
        /*@ {
        assert RawVec(t, ?rbuf, alloc_id, ?ptr, ?cap);
        RawVec_inv::<T, A>();
        close array_at_lft::<T>(alloc_id.lft, ptr, 0, nil);
        close foreach(nil, own::<T>(t));
        close Vec_parts::<T, A>(t, r, alloc_id, ptr, cap, nil);
        } @*/
        r
    }

    #[inline]
    #[stable(feature = "allocator_api", since = "1.100.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub const unsafe fn from_parts_in(
        ptr: NonNull<T>,
        length: usize,
        capacity: usize,
        alloc: A,
    ) -> Self
    /*@
    req thread_token(?t) &*&
        Allocator(t, alloc, ?alloc_id) &*&
        0 <= length &*& length <= capacity &*&
        capacity * std::mem::size_of::<T>() <= isize::MAX &*&
        ptr.as_ptr() as usize % std::mem::align_of::<T>() == 0 &*&
        (if capacity * std::mem::size_of::<T>() == 0 {
            true
        } else {
            Layout::new::<T>().repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
            alloc_block_in(alloc_id, ptr.as_ptr() as *u8, allocLayout)
        }) &*&
        array_at_lft(alloc_id.lft, ptr.as_ptr(), length, ?elems) &*& foreach(elems, own::<T>(t)) &*&
        (if std::mem::size_of::<T>() == 0 {
            true
        } else {
            array_at_lft_(alloc_id.lft, ptr.as_ptr() + length, capacity - length, _)
        });
    @*/
    //@ ens thread_token(t) &*& <Vec<T, A>>.own(t, result);
    {
        let r = unsafe { Vec { buf: RawVec::from_nonnull_in(ptr, capacity, alloc), len: length } };
        /*@ {
        assert RawVec(t, ?rbuf, alloc_id, ptr.as_ptr(), ?cap_);
        RawVec_inv::<T, A>();
        if std::mem::size_of::<T>() == 0 {
            close array_at_lft_::<u8>(alloc_id.lft, (ptr.as_ptr() + length) as *u8, 0, nil);
            u8s_at_lft__to_array_at_lft_::<T>(ptr.as_ptr() + length, cap_ - length);
        }
        close Vec_parts::<T, A>(t, r, alloc_id, ptr.as_ptr(), cap_, elems);
        close <Vec<T, A>>.own(t, r);
        } @*/
        r
    }

    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const fn capacity(&self) -> usize
    //@ req pointer_within_limits(&(*self).buf) == true &*& [_]RawVec_share_(?k, ?t, &(*self).buf, ?alloc_id, ?ptr, ?cap) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == cap;
    /*@
    safety_proof {
        open <Vec<T, A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ let buf_ref = precreate_ref(&(*self).buf);
        //@ init_ref_RawVec_(buf_ref);
        //@ open_frac_borrow(k, ref_initialized_(buf_ref), q/2);
        //@ open [?f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
        let r = self.buf.capacity();
        //@ close [f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
        //@ close_frac_borrow(f, ref_initialized_(buf_ref));
        r
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn reserve(&mut self, additional: usize)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?v0 &*& Vec_parts::<T, A>(t, v0, ?alloc_id, ?ptr0, ?cap0, ?elems);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?v1 &*& Vec_parts::<T, A>(t, v1, alloc_id, ?ptr1, ?cap1, elems) &*&
        v1.len == v0.len &*& v1.len + additional <= cap1;
    @*/
    /*@
    safety_proof {
        open <Vec<T, A>>.own(_t, *self);
        call();
        close <Vec<T, A>>.own(_t, *self);
    }
    @*/
    {
        //@ open Vec_parts::<T, A>(t, v0, alloc_id, ptr0, cap0, elems);
        //@ open_points_to(self);
        //@ close_points_to(&(*self).buf);
        //@ array_at_lft_to_array_at_lft_(ptr0);
        //@ assert array_at_lft_(alloc_id.lft, ptr0 + v0.len, cap0 - v0.len, ?spare0);
        //@ array_at_lft__join(ptr0);
        self.buf.reserve(self.len, additional);
        /*@ {
        open_points_to(&(*self).buf);
        close_points_to(self);
        assert *self |-> ?v1;
        assert RawVec(t, v1.buf, alloc_id, ?ptr1, ?cap1);
        assert array_at_lft_(alloc_id.lft, ptr1, cap1, ?vs1);
        RawVec_inv::<T, A>();
        array_at_lft__split(ptr1, v0.len);
        take_take_le(v0.len, cap0, vs1);
        take_append_exact(map(some, elems), spare0);
        array_at_lft__to_array_at_lft(ptr1, elems);
        close Vec_parts::<T, A>(t, v1, alloc_id, ptr1, cap1, elems);
        } @*/
    }

    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const fn as_mut_ptr(&mut self) -> *mut T
    //@ req (*self).buf |-> ?buf &*& RawVec(?t, buf, ?alloc_id, ?ptr, ?cap);
    //@ ens (*self).buf |-> ?buf1 &*& RawVec(t, buf1, alloc_id, ptr, cap) &*& result == ptr;
    /*@
    safety_proof {
        open_points_to(self);
        close_points_to(&(*self).buf);
        open <Vec<T, A>>.own(_t, ?v);
        open Vec_parts::<T, A>(_t, v, ?alloc_id, ?ptr, ?cap, ?elems);
        call();
        open_points_to(&(*self).buf);
        close_points_to(self);
        assert *self |-> ?v1;
        close Vec_parts::<T, A>(_t, v1, alloc_id, ptr, cap, elems);
        close <Vec<T, A>>.own(_t, v1);
    }
    @*/
    {
        //@ let k = begin_lifetime();
        //@ points_to_limits(&(*self).buf);
        //@ share_RawVec(k, &(*self).buf);
        //@ let buf_ref = precreate_ref(&(*self).buf);
        //@ init_ref_RawVec_(buf_ref);
        //@ open_frac_borrow(k, ref_initialized_(buf_ref), 1/2);
        //@ open [?f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
        let r = self.buf.ptr();
        //@ close [f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
        //@ close_frac_borrow(f, ref_initialized_(buf_ref));
        //@ end_lifetime(k);
        //@ end_share_RawVec(&(*self).buf);
        r
    }

    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub const unsafe fn set_len(&mut self, new_len: usize)
    //@ req (*self).len |-> ?_old;
    //@ ens (*self).len |-> new_len;
    {
        self.len = new_len;
    }

    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const fn len(&self) -> usize
    //@ req [?f](*self).len |-> ?n &*& n <= std::mem::MAX_SLICE_LEN::<T>();
    //@ ens [f](*self).len |-> n &*& result == n;
    /*@
    safety_proof {
        open <Vec<T, A>>.share(?k, _t, self);
        assert [?q]lifetime_token(k);
        assert [_]exists::<usize>(?len);
        open_frac_borrow(k, Vec_len_val::<T, A>(self, len), q);
        open [?f]Vec_len_val::<T, A>(self, len)();
        call();
        close [f]Vec_len_val::<T, A>(self, len)();
        close_frac_borrow(f, Vec_len_val::<T, A>(self, len));
    }
    @*/
    {
        let len = self.len;
        unsafe { intrinsics::assume(len <= T::MAX_SLICE_LEN) };
        len
    }

    #[inline]
    unsafe fn append_elements(&mut self, other: *const [T])
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?v0 &*& Vec_parts::<T, A>(t, v0, ?alloc_id, ?ptr0, ?cap0, ?elems0) &*&
        exists::<lifetime_t>(?kl) &*& [?q]lifetime_token(kl) &*& lifetime_inclusion(kl, lft_of_type::<A>()) == true &*&
        exists::<bool>(?from_shared_tc) &*&
        if from_shared_tc {
            [?qs]lifetime_token(?ks) &*&
            TrivialClone_slice_pre::<T>(ks, t, other) &*&
            ens thread_token(t) &*&
                *self |-> ?v1 &*& Vec_parts::<T, A>(t, v1, alloc_id, ?ptr1, ?cap1, ?elems1) &*&
                [q]lifetime_token(kl) &*&
                [qs]lifetime_token(ks)
        } else {
            [?fo]((other as *T)[..other.len()] |-> ?other_elems) &*&
            foreach(other_elems, own::<T>(t)) &*&
            ens thread_token(t) &*&
                *self |-> ?v1 &*& Vec_parts::<T, A>(t, v1, alloc_id, ?ptr1, ?cap1, append(elems0, other_elems)) &*&
                [q]lifetime_token(kl) &*&
                [fo]((other as *T)[..other.len()] |-> other_elems)
        };
    @*/
    //@ ens true;
    {
        self.reserve(other.len());
        /*@ {
        assert *self |-> ?vm;
        open Vec_parts::<T, A>(t, vm, alloc_id, ?ptrm, ?capm, elems0);
        RawVec_inv::<T, A>();
        lifetime_inclusion_trans(kl, lft_of_type::<A>(), alloc_id.lft);
        lifetime_token_trade(kl, q, alloc_id.lft);
        close Vec_parts::<T, A>(t, vm, alloc_id, ptrm, capm, elems0);
        if from_shared_tc {
            open TrivialClone_slice_pre::<T>(?ks, t, other);
            assert [?qs]lifetime_token(ks);
            trivial_clone_slice_frac::<T>(ks, t, other);
            open exists::<list<T>>(?tc_elems);
            let fo = open_frac_borrow(ks, mk_array::<T>(other as *T, other.len(), tc_elems), qs);
            open [fo]mk_array::<T>(other as *T, other.len(), tc_elems)();
        }
        } @*/
        //@ assert [?qa]lifetime_token(alloc_id.lft);
        unsafe {
            self.append_elements_unreserved(other);
        }
        /*@ {
        if from_shared_tc {
            assert [?fo]((other as *T)[..other.len()] |-> ?tc_elems);
            close [fo]mk_array::<T>(other as *T, other.len(), tc_elems)();
            close_frac_borrow(fo, mk_array::<T>(other as *T, other.len(), tc_elems));
        }
        lifetime_token_trade_back(qa, alloc_id.lft);
        } @*/
    }

    #[inline]
    unsafe fn append_elements_unreserved(&mut self, other: *const [T])
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?v0 &*& Vec_parts::<T, A>(t, v0, ?alloc_id, ?ptr0, ?cap0, ?elems0) &*&
        v0.len + other.len() <= cap0 &*&
        [?q]lifetime_token(alloc_id.lft) &*&
        [?fo]((other as *T)[..other.len()] |-> ?other_elems) &*&
        foreach(other_elems, own::<T>(t));
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?v1 &*& Vec_parts::<T, A>(t, v1, alloc_id, ptr0, cap0, append(elems0, other_elems)) &*&
        [q]lifetime_token(alloc_id.lft) &*&
        [fo]((other as *T)[..other.len()] |-> other_elems);
    @*/
    {
        let count = other.len();
        //@ open Vec_parts::<T, A>(t, v0, alloc_id, ptr0, cap0, elems0);
        //@ len_le_max_slice_len::<T>(v0.len, cap0);
        //@ open_points_to(self);
        //@ close_points_to(&(*self).buf);
        //@ let self_ref = precreate_ref(self);
        //@ open_ref_init_perm_Vec(self_ref);
        //@ init_ref_readonly(&(*self_ref).buf, 1/2);
        //@ init_ref_readonly(&(*self_ref).len, 1/2);
        //@ init_ref_padding_Vec(self_ref, 1/2);
        //@ close_ref_initialized_Vec(self_ref);
        let len = self.len();
        //@ open_ref_initialized_Vec(self_ref);
        //@ end_ref_readonly(&(*self_ref).buf);
        //@ end_ref_readonly(&(*self_ref).len);
        //@ end_ref_padding_Vec(self_ref);
        if count > 0 {
            unsafe {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ mul_mono_l(len, cap0, std::mem::size_of::<T>());
                //@ array_at_lft__split(ptr0 + len, count);
                //@ open_array_at_lft_(ptr0 + len, q);
                ptr::copy_nonoverlapping(other as *const T, self.as_mut_ptr().add(len), count);
                //@ close_array_at_lft(ptr0 + len);
                //@ array_at_lft_join(ptr0);
                //@ foreach_append(elems0, other_elems);
            };
        } else {
            /*@ {
            match other_elems { nil => {} cons(h, tl) => {} }
            open foreach(nil, own::<T>(t));
            append_nil(elems0);
            } @*/
        }
        self.len += count;
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ assert *self |-> ?v1;
        //@ close Vec_parts::<T, A>(t, v1, alloc_id, ptr0, cap0, append(elems0, other_elems));
    }

    fn extend_desugared<I: Iterator<Item = T>>(&mut self, mut iterator: I)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?v0 &*& <Vec<T, A>>.own(t, v0) &*&
        <I>.own(t, iterator);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?v1 &*& <Vec<T, A>>.own(t, v1);
    @*/
    {
        //@ assert [?q]lifetime_token(?flft);
        while let Some(element) = {
            /*@
            inv thread_token(t) &*&
                *self |-> ?vc &*& <Vec<T, A>>.own(t, vc) &*&
                iterator |-> ?itc &*& <I>.own(t, itc) &*&
                [q]lifetime_token(flft);
            @*/
            iter_next__VeriFast_wrapper(&mut iterator)
        } {
            //@ open <std::option::Option<T>>.own(t, _);
            //@ let el = element;
            //@ open <Vec<T, A>>.own(t, vc);
            //@ open Vec_parts::<T, A>(t, vc, ?alloc_id, ?ptr0, ?cap0, ?elems0);
            //@ len_le_max_slice_len::<T>(vc.len, cap0);
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            //@ let self_ref1 = precreate_ref(self);
            //@ open_ref_init_perm_Vec(self_ref1);
            //@ init_ref_readonly(&(*self_ref1).buf, 1/2);
            //@ init_ref_readonly(&(*self_ref1).len, 1/2);
            //@ init_ref_padding_Vec(self_ref1, 1/2);
            //@ close_ref_initialized_Vec(self_ref1);
            let len = self.len();
            //@ open_ref_initialized_Vec(self_ref1);
            //@ end_ref_readonly(&(*self_ref1).buf);
            //@ end_ref_readonly(&(*self_ref1).len);
            //@ end_ref_padding_Vec(self_ref1);
            //@ let kc = begin_lifetime();
            //@ points_to_limits(&(*self).buf);
            //@ share_RawVec(kc, &(*self).buf);
            //@ let vref = precreate_ref(self);
            //@ open_ref_init_perm_Vec(vref);
            //@ init_ref_RawVec_(&(*vref).buf);
            //@ let klong_buf = open_frac_borrow_strong(kc, ref_initialized_(&(*vref).buf), 1/2);
            //@ open [?f_buf]ref_initialized_::<RawVec<T, A>>(&(*vref).buf)();
            //@ init_ref_readonly(&(*vref).len, 1/2);
            //@ init_ref_padding_Vec(vref, 1/2);
            /*@ {
            pred P() = ref_padding_initialized(vref) &*& ref_initialized(&(*vref).len);
            close [1 - f_buf]P();
            close_ref_initialized_Vec(vref);
            open P();
            } @*/
            //@ assert pointer_within_limits(ref_origin(&(*self).buf)) == true;
            let cap = self.capacity();
            /*@ {
            open_ref_initialized_Vec(vref);
            end_ref_readonly(&(*vref).len);
            end_ref_padding_Vec(vref);
            close [f_buf]ref_initialized_::<RawVec<T, A>>(&(*vref).buf)();
            {
                pred CtxBuf() = true;
                produce_lem_ptr_chunk frac_borrow_convert_strong(
                    CtxBuf,
                    scaledp(f_buf, ref_initialized_(&(*vref).buf)),
                    klong_buf,
                    f_buf,
                    ref_initialized_(&(*vref).buf)
                )() {
                    open CtxBuf();
                    open scaledp(f_buf, ref_initialized_(&(*vref).buf))();
                } {
                    close CtxBuf();
                    close scaledp(f_buf, ref_initialized_(&(*vref).buf))();
                    close_frac_borrow_strong(
                        klong_buf,
                        ref_initialized_(&(*vref).buf),
                        scaledp(f_buf, ref_initialized_(&(*vref).buf))
                    );
                    leak full_borrow(klong_buf, scaledp(f_buf, ref_initialized_(&(*vref).buf)));
                }
            }
            end_lifetime(kc);
            end_share_RawVec(&(*self).buf);
            } @*/
            //@ open_points_to(&(*self).buf);
            //@ close_points_to(self);
            //@ assert *self |-> ?vm0;
            //@ close Vec_parts::<T, A>(t, vm0, alloc_id, ptr0, cap0, elems0);
            if len == cap {
                let lower: usize;
                {
                    //@ let k_sh = begin_lifetime();
                    //@ close_full_borrow_content::<I>(t, &iterator);
                    //@ borrow(k_sh, <I>.full_borrow_content(t, &iterator));
                    //@ produce_type_interp::<I>();
                    //@ share_full_borrow::<I>(k_sh, t, &iterator);
                    //@ let it_ref = precreate_ref(&iterator);
                    //@ init_ref_share::<I>(k_sh, t, it_ref);
                    //@ leak type_interp::<I>();
                    //@ open_frac_borrow(k_sh, ref_initialized_(it_ref), 1/2);
                    //@ open [?f_it]ref_initialized_::<I>(it_ref)();
                    {
                        //@ let_lft 'sh = k_sh;
                        lower = iter_size_hint_lower__VeriFast_wrapper/*@::<T, I, 'sh>@*/(&iterator);
                    }
                    //@ close [f_it]ref_initialized_::<I>(it_ref)();
                    //@ close_frac_borrow(f_it, ref_initialized_(it_ref));
                    //@ end_lifetime(k_sh);
                    //@ borrow_end(k_sh, <I>.full_borrow_content(t, &iterator));
                    //@ open_full_borrow_content::<I>(t, &iterator);
                }
                self.reserve(lower.saturating_add(1));
            }
            //@ assert *self |-> ?vm1;
            //@ open Vec_parts::<T, A>(t, vm1, alloc_id, ?ptr1, ?cap1, elems0);
            //@ RawVec_inv::<T, A>();
            //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
            //@ lifetime_token_trade(flft, q, alloc_id.lft);
            //@ assert [?qa]lifetime_token(alloc_id.lft);
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            unsafe {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ mul_mono_l(len, cap1, std::mem::size_of::<T>());
                //@ open array_at_lft_(alloc_id.lft, ptr1 + len, cap1 - len, _);
                //@ open_points_to_at_lft_(ptr1 + len, qa);
                ptr::write(self.as_mut_ptr().add(len), element);
                //@ close_points_to_at_lft(ptr1 + len);
                //@ close array_at_lft::<T>(alloc_id.lft, ptr1 + len + 1, 0, nil);
                //@ close array_at_lft::<T>(alloc_id.lft, ptr1 + len, 1, [el]);
                //@ array_at_lft_join(ptr1);
                //@ close foreach(nil, own::<T>(t));
                //@ close own::<T>(t)(el);
                //@ close foreach([el], own::<T>(t));
                //@ foreach_append(elems0, [el]);
                //@ lifetime_token_trade_back(qa, alloc_id.lft);
                self.set_len(len + 1);
            }
            //@ open_points_to(&(*self).buf);
            //@ close_points_to(self);
            //@ assert *self |-> ?vm2;
            //@ close Vec_parts::<T, A>(t, vm2, alloc_id, ptr1, cap1, append(elems0, [el]));
            //@ close <Vec<T, A>>.own(t, vm2);
        }
        //@ open <std::option::Option<T>>.own(t, _);
    }

    fn extend_trusted(&mut self, _iterator: impl iter::TrustedLen<Item = T>) {
        loop {}
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn into_iter(self) -> IntoIter<T, A> {
        loop {}
    }
}

// 1-line safe-trait wrappers (automatically inlined by `refinement-checker`) used to
// invoke generic `Iterator::{next, size_hint}` and local specialization traits without
// hitting VeriFast 26.10's missing `Iterator::size_hint` spec or `fn_specializer` loop
// on specless local trait declarations.
fn iter_next__VeriFast_wrapper<T, I: Iterator<Item = T>>(it: &mut I) -> Option<T>
//@ req thread_token(?t) &*& *it |-> ?it0 &*& <I>.own(t, it0);
//@ ens thread_token(t) &*& *it |-> ?it1 &*& <I>.own(t, it1) &*& <std::option::Option<T>>.own(t, result);
{
    it.next()
}

fn iter_size_hint_lower__VeriFast_wrapper<'a, T, I: Iterator<Item = T>>(it: &'a I) -> usize
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<I>.share('a, t, it));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ assume_correct
{
    let (lower, _) = it.size_hint();
    lower
}

fn spec_extend_call__VeriFast_wrapper<T, I: Iterator<Item = T>>(vec: &mut Vec<T>, iter: I)
//@ req thread_token(?t) &*& t == currentThread &*& *vec |-> ?v0 &*& <Vec<T, Global>>.own(t, v0) &*& <I>.own(t, iter);
//@ ens thread_token(t) &*& *vec |-> ?v1 &*& <Vec<T, Global>>.own(t, v1);
//@ assume_correct
{
    <Vec<T> as SpecExtend<T, I>>::spec_extend(vec, iter)
}

fn spec_from_iter_nested_call__VeriFast_wrapper<T, I: Iterator<Item = T>>(iter: I) -> Vec<T>
//@ req thread_token(?t) &*& t == currentThread &*& <I>.own(t, iter);
//@ ens thread_token(t) &*& <Vec<T, Global>>.own(t, result);
//@ assume_correct
{
    SpecFromIterNested::from_iter(iter)
}

// Non-vacuity client proof: starts from ordinary caller state ONLY (`<T>.own` and
// `<A1>.own` / `<A2>.own` — NO `<Vec>.own` or `<IntoIter>.own` in `req`), builds real
// `Vec` instances via `Vec::new()` / `Vec::new_in(a1)` and real 1-element `IntoIter`
// instances via `into_iter::make_into_iter_1__VeriFast_wrapper`, and invokes all 5
// generic `SpecFromIter` / `SpecFromIterNested` / `SpecExtend` targets (plus real
// `Vec::extend_desugared` and `Vec::append_elements`).
fn client_spec_iter__VeriFast_wrapper<T, A1: Allocator, A2: Allocator>(
    x0: T,
    x1: T,
    x2: T,
    x3: T,
    x4: T,
    a1: A1,
    a2: A2,
) -> Vec<T, A1>
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, x0) &*& <T>.own(t, x1) &*& <T>.own(t, x2) &*& <T>.own(t, x3) &*& <T>.own(t, x4) &*& <A1>.own(t, a1) &*& <A2>.own(t, a2);
//@ ens thread_token(t) &*& <Vec<T, A1>>.own(t, result);
{
    //@ close <alloc::Global>.own(t, alloc::Global {});
    let it0 = into_iter::make_into_iter_1__VeriFast_wrapper(x0, Global);
    //@ into_iter::IntoIter_len_to_own::<T, Global>(t, it0, 1);
    let v0 = spec_from_iter::spec_from_iter_into_iter_body__VeriFast_wrapper(it0);
    core::mem::drop(v0);

    //@ close <alloc::Global>.own(t, alloc::Global {});
    let it1 = into_iter::make_into_iter_1__VeriFast_wrapper(x1, Global);
    //@ into_iter::IntoIter_len_to_own::<T, Global>(t, it1, 1);
    let v1 = spec_from_iter::spec_from_iter_default_body__VeriFast_wrapper(it1);
    core::mem::drop(v1);

    //@ close <alloc::Global>.own(t, alloc::Global {});
    let it2 = into_iter::make_into_iter_1__VeriFast_wrapper(x2, Global);
    //@ into_iter::IntoIter_len_to_own::<T, Global>(t, it2, 1);
    let v2 = spec_from_iter_nested::spec_from_iter_nested_default_body__VeriFast_wrapper(it2);
    core::mem::drop(v2);

    //@ close <alloc::Global>.own(t, alloc::Global {});
    let it4 = into_iter::make_into_iter_1__VeriFast_wrapper(x4, Global);
    //@ into_iter::IntoIter_len_to_own::<T, Global>(t, it4, 1);
    let mut v4 = Vec::<T>::new();
    //@ close_points_to(&v4.buf.inner.alloc);
    //@ close_points_to(&v4.buf.inner);
    //@ close_points_to(&v4.buf);
    spec_extend::spec_extend_default_body__VeriFast_wrapper(&mut v4, it4);
    //@ open_points_to(&v4);
    //@ leak raw_vec::RawVecInner_alloc::<Global>(&v4.buf.inner, _);
    //@ open_points_to(&v4.buf.inner.alloc);
    core::mem::drop(v4);

    let it3 = into_iter::make_into_iter_1__VeriFast_wrapper(x3, a2);
    //@ into_iter::IntoIter_len_to_own::<T, A2>(t, it3, 1);
    //@ std::alloc::open_Allocator_own::<A1>(a1);
    let mut v3 = Vec::<T, A1>::new_in(a1);
    //@ close_points_to(&v3.buf.inner);
    //@ close_points_to(&v3.buf);
    spec_extend::spec_extend_into_iter_body__VeriFast_wrapper(&mut v3, it3);
    //@ open_points_to(&v3);
    v3
}

// Non-vacuity client proof for `SpecExtend<&'a u8, slice::Iter<'a, u8>>`:
// constructs a real `Vec<u8, A>` via `Vec::new_in(alloc)` (no `<Vec>.own` in `req`),
// relies on `is_TrivialClone_u8_def()`, and invokes `spec_extend`.
fn client_spec_iter_slice_u8__VeriFast_wrapper<'a, A: Allocator>(
    alloc: A,
    it: core::slice::Iter<'a, u8>,
) -> Vec<u8, A>
//@ req thread_token(?t) &*& t == currentThread &*& <A>.own(t, alloc) &*& <std::slice::Iter<'a, u8>>.own(t, it) &*& [?qa]lifetime_token('a);
//@ ens thread_token(t) &*& <Vec<u8, A>>.own(t, result) &*& [qa]lifetime_token('a);
{
    //@ std::alloc::open_Allocator_own::<A>(alloc);
    let mut v = Vec::<u8, A>::new_in(alloc);
    //@ close_points_to(&v.buf.inner);
    //@ close_points_to(&v.buf);
    unsafe {
        spec_extend::spec_extend_slice_body__VeriFast_wrapper/*@::<'a, u8, A, 'a>@*/(&mut v, it);
    }
    //@ open_points_to(&v);
    v
}

