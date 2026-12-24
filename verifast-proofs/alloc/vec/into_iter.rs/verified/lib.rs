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
    pred_ctor Global_val(l: *Global)(;) = *l |-> Global {};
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
                close Global_own(t, Global {});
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
            pred Ctx() = ref_readonly_end_token(p, x, f/2) &*& [f/2](*x |-> Global {}) &*& [1 - f/2]ref_initialized(p);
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

#[stable(feature = "rust1", since = "1.0.0")]
pub(crate) unsafe trait AsVecIntoIter {
    type Item;
    fn as_into_iter(&mut self) -> &mut into_iter::IntoIter<Self::Item>;
}

#[stable(feature = "rust1", since = "1.0.0")]
pub struct Vec<T, #[stable(feature = "rust1", since = "1.0.0")] A: crate::alloc::Allocator = crate::alloc::Global> {
    buf: raw_vec::RawVec<T, A>,
    len: usize,
}

impl<T, A: crate::alloc::Allocator> Vec<T, A> {
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn new_in(alloc: A) -> Self {
        Self { buf: raw_vec::RawVec::new_in(alloc), len: 0 }
    }
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn into_iter(self) -> into_iter::IntoIter<T, A> {
        loop {}
    }
}

#[derive(Clone, Copy)]
#[repr(align(16))]
pub(crate) struct CopyAlignedZst(pub crate::alloc::Global);

#[derive(Clone, Copy)]
pub(crate) struct CopyNonPow2(pub u8, pub u8, pub u8);

#[derive(Clone, Copy)]
#[repr(C)]
pub(crate) struct CopyPadded(pub u16, pub u8);

#[derive(Clone, Copy)]
#[repr(align(16))]
pub(crate) struct CopyOverAligned(pub u8);

// Non-vacuity client proof for `__iterator_get_unchecked` across composite `Copy`
// shapes: over-aligned ZST (`align(16)`), 3-byte non-power-of-two stride, align-2
// padded struct `(u16, u8)`, align-16 over-aligned padded struct, and generic
// `Option<CopyNonPow2>` via `dup_own_option` — all discharged with zero `assume`.
fn client_into_iter_get_unchecked_shapes__VeriFast_wrapper<A: crate::alloc::Allocator>(
    x0: u8,
    y0: u16,
    a0: A,
    a1: A,
    a2: A,
    a3: A,
    a4: A,
) -> u8
//@ req thread_token(?t) &*& t == currentThread &*& <u8>.own(t, x0) &*& <u16>.own(t, y0) &*& <A>.own(t, a0) &*& <A>.own(t, a1) &*& <A>.own(t, a2) &*& <A>.own(t, a3) &*& <A>.own(t, a4);
//@ ens thread_token(t) &*& <u8>.own(t, result);
{
    // 1. Over-aligned ZST (`size == 0`, `align == 16`)
    let z = CopyAlignedZst(crate::alloc::Global);
    //@ close alloc::Global_own(t, z.0);
    //@ close CopyAlignedZst_own(t, z);
    //@ produce_lem_ptr_chunk into_iter::dup_own_t<CopyAlignedZst>(own::<CopyAlignedZst>(t))(v_) { open own::<CopyAlignedZst>(t)(v_); open CopyAlignedZst_own(t, v_); close alloc::Global_own(t, v_.0); close CopyAlignedZst_own(t, v_); close CopyAlignedZst_own(t, v_); close own::<CopyAlignedZst>(t)(v_); close own::<CopyAlignedZst>(t)(v_); };
    let ez = unsafe { crate::into_iter::verify_get_unchecked_for_copy__VeriFast_wrapper(z, a0) };
    //@ leak into_iter::is_dup_own_t::<CopyAlignedZst>(_, _);
    //@ open CopyAlignedZst_own(t, ez);
    //@ open alloc::Global_own(t, ez.0);

    // 2. Non-power-of-two stride (`size == 3`, `align == 1`)
    let np = CopyNonPow2(x0, x0, x0);
    //@ close u8_own(t, x0);
    //@ close u8_own(t, x0);
    //@ close CopyNonPow2_own(t, np);
    //@ produce_lem_ptr_chunk into_iter::dup_own_t<CopyNonPow2>(own::<CopyNonPow2>(t))(v_) { open own::<CopyNonPow2>(t)(v_); open CopyNonPow2_own(t, v_); close u8_own(t, v_.0); close u8_own(t, v_.1); close u8_own(t, v_.2); close CopyNonPow2_own(t, v_); close CopyNonPow2_own(t, v_); close own::<CopyNonPow2>(t)(v_); close own::<CopyNonPow2>(t)(v_); };
    let enp = unsafe { crate::into_iter::verify_get_unchecked_for_copy__VeriFast_wrapper(np, a1) };
    //@ leak into_iter::is_dup_own_t::<CopyNonPow2>(_, _);

    // 3. Padded struct (`size == 4`, `align == 2`, trailing pad byte)
    let pad = CopyPadded(y0, x0);
    //@ close u8_own(t, x0);
    //@ close CopyPadded_own(t, pad);
    //@ produce_lem_ptr_chunk into_iter::dup_own_t<CopyPadded>(own::<CopyPadded>(t))(v_) { open own::<CopyPadded>(t)(v_); open CopyPadded_own(t, v_); close u16_own(t, v_.0); close u8_own(t, v_.1); close CopyPadded_own(t, v_); close CopyPadded_own(t, v_); close own::<CopyPadded>(t)(v_); close own::<CopyPadded>(t)(v_); };
    let epad = unsafe { crate::into_iter::verify_get_unchecked_for_copy__VeriFast_wrapper(pad, a2) };
    //@ leak into_iter::is_dup_own_t::<CopyPadded>(_, _);
    //@ open CopyPadded_own(t, epad);
    //@ open u16_own(t, epad.0);
    //@ open u8_own(t, epad.1);

    // 4. Over-aligned padded struct (`size == 16`, `align == 16`, 15 pad bytes)
    let oa = CopyOverAligned(x0);
    //@ close u8_own(t, x0);
    //@ close CopyOverAligned_own(t, oa);
    //@ produce_lem_ptr_chunk into_iter::dup_own_t<CopyOverAligned>(own::<CopyOverAligned>(t))(v_) { open own::<CopyOverAligned>(t)(v_); open CopyOverAligned_own(t, v_); close u8_own(t, v_.0); close CopyOverAligned_own(t, v_); close CopyOverAligned_own(t, v_); close own::<CopyOverAligned>(t)(v_); close own::<CopyOverAligned>(t)(v_); };
    let eoa = unsafe { crate::into_iter::verify_get_unchecked_for_copy__VeriFast_wrapper(oa, a3) };
    //@ leak into_iter::is_dup_own_t::<CopyOverAligned>(_, _);
    //@ open CopyOverAligned_own(t, eoa);
    //@ open u8_own(t, eoa.0);

    // 5. Generic compositional `Option<CopyNonPow2>` via `dup_own_option`
    let opt_np = Some(enp);
    //@ close std::option::Option_own::<CopyNonPow2>(t, opt_np);
    //@ produce_lem_ptr_chunk into_iter::dup_own_t<std::option::Option<CopyNonPow2>>(own::<std::option::Option<CopyNonPow2>>(t))(v_) { open own::<std::option::Option<CopyNonPow2>>(t)(v_); produce_lem_ptr_chunk into_iter::dup_own_t<CopyNonPow2>(own::<CopyNonPow2>(t))(u_) { open own::<CopyNonPow2>(t)(u_); open CopyNonPow2_own(t, u_); close u8_own(t, u_.0); close u8_own(t, u_.1); close u8_own(t, u_.2); close CopyNonPow2_own(t, u_); close CopyNonPow2_own(t, u_); close own::<CopyNonPow2>(t)(u_); close own::<CopyNonPow2>(t)(u_); } { into_iter::dup_own_option::<CopyNonPow2>(t, v_); } close own::<std::option::Option<CopyNonPow2>>(t)(v_); close own::<std::option::Option<CopyNonPow2>>(t)(v_); };
    let eopt = unsafe { crate::into_iter::verify_get_unchecked_for_copy__VeriFast_wrapper(opt_np, a4) };
    //@ leak into_iter::is_dup_own_t::<std::option::Option<CopyNonPow2>>(_, _);
    //@ open std::option::Option_own::<CopyNonPow2>(t, eopt);
    match eopt {
        Some(v) => {
            //@ open CopyNonPow2_own(t, v);
            //@ open u8_own(t, v.1);
            //@ open u8_own(t, v.2);
            v.0
        }
        None => {
            //@ close u8_own(t, x0);
            x0
        }
    }
}
