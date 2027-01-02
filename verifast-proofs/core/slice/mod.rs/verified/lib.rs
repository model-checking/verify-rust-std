// verifast_options{skip_specless_fns}

#![no_core]
#![rustc_coherence_is_core]
#![allow(
    internal_features,
    incomplete_features,
    dead_code,
    unused_imports,
    unused_variables,
    unused_unsafe,
    deprecated,
    warnings
)]
#![feature(
    no_core,
    prelude_import,
    fn_traits,
    adt_const_params,
    allow_internal_unsafe,
    allow_internal_unstable,
    arbitrary_self_types_pointers,
    auto_traits,
    cfg_overflow_checks,
    cfg_sanitize,
    cfg_target_has_atomic,
    cfg_ub_checks,
    const_clone,
    const_closures,
    const_cmp,
    const_destruct,
    const_eval_select,
    const_iter,
    const_precise_live_drops,
    const_select_unpredictable,
    const_trait_impl,
    core_intrinsics,
    coverage_attribute,
    decl_macro,
    deprecated_suggestion,
    derive_const,
    diagnostic_on_const,
    doc_cfg,
    doc_notable_trait,
    extern_types,
    freeze_impls,
    fundamental,
    impl_restriction,
    intra_doc_pointers,
    intrinsics,
    lang_items,
    link_cfg,
    macro_metavar_expr,
    macro_metavar_expr_concat,
    marker_trait_attr,
    min_specialization,
    multiple_supertrait_upcastable,
    must_not_suspend,
    negative_impls,
    pattern_types,
    pin_macro_internals,
    proc_macro_hygiene,
    register_tool,
    repr_simd,
    rustc_attrs,
    rustdoc_internals,
    simd_ffi,
    sized_type_properties,
    splat,
    staged_api,
    stmt_expr_attributes,
    strict_provenance_lints,
    trait_alias,
    transparent_unions,
    try_blocks,
    ub_checks,
    unboxed_closures,
    unsized_fn_params,
    with_negative_coherence,
    slice_internals,
    slice_from_ptr_range,
    slice_range,
    slice_index_methods,
    slice_pattern,
    slice_ptr_get,
    slice_swap_unchecked,
    slice_take,
    slice_split_once,
    slice_partition_dedup,
    slice_as_chunks,
    slice_flatten,
    slice_from_raw_parts,
    array_as_slice,
    array_windows,
    ascii_char,
    ascii_char_variants,
    bstr,
    char_internals,
    clone_to_uninit,
    const_convert,
    const_default,
    const_index,
    const_ops,
    const_option_ops,
    const_result_trait_fn,
    const_slice_make_iter,
    const_try,
    core_private_bignum,
    exact_size_is_empty,
    extend_one,
    fmt_arguments_from_str,
    fmt_internals,
    iter_advance_by,
    iter_next_chunk,
    maybe_uninit_slice,
    maybe_uninit_uninit_array_transpose,
    never_type,
    non_null_from_ref,
    num_internals,
    one_sided_range,
    panic_internals,
    portable_simd,
    ptr_as_ref_unchecked,
    ptr_cast_array,
    ptr_internals,
    ptr_metadata,
    ptr_sub_ptr,
    range_bounds_is_empty,
    raw_slice_split,
    specialization,
    split_array,
    split_as_slice,
    str_internals,
    temporary_niche_types,
    trivial_clone,
    trusted_len,
    trusted_random_access,
    uint_carryless_mul,
    unchecked_neg,
    unchecked_shifts,
    unicode_internals,
    unsafe_cell_access
)]
#![register_tool(lint)]
#![stable(feature = "rust1", since = "1.0.0")]

extern crate core;

mod vf_prelude {
    pub use core::prelude::rust_2024::{
        AsMut, AsRef, Clone, Copy, Debug, Drop, Eq, Fn, FnMut, FnOnce, From, Future, Into,
        IntoFuture, IntoIterator, Iterator, Option, Ord, PartialEq, PartialOrd, Result, Send,
        Sized, Sync, TryFrom, TryInto, Unpin, align_of, align_of_val, assert, assert_eq,
        assert_ne, cfg, column, compile_error, concat, debug_assert, debug_assert_eq,
        debug_assert_ne, derive, env, file, format_args, include, include_bytes, include_str, line,
        matches, module_path, option_env, panic, size_of, size_of_val, stringify, todo,
        unimplemented, unreachable, write, writeln,
        Option::{None, Some},
        Result::{Err, Ok},
    };
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_default", issue = "143894")]
    pub const trait Default: Sized {
        fn default() -> Self;
    }
}

#[prelude_import]
#[allow(unused)]
use vf_prelude::*;

// Non-verified shims for unrelated specless functions (`split_at_unchecked`, `copy_from_slice_impl`)
// so stock VeriFast 26.10's MIR exporter and refinement-checker process `slice/mod.rs` cleanly.
// Neither shim is called by `binary_search_by`, `rotate_left`, `rotate_right`, `len`, or `as_mut_ptr`.
mod intrinsics {
    pub use core::intrinsics::*;
    pub const unsafe fn unchecked_sub(a: usize, b: usize) -> usize {
        a - b
    }
}

mod panic {
    pub use core::panic::*;
    pub macro const_panic($msg:literal, $($rest:tt)*) {
        core::panic!($msg)
    }
}

pub(crate) mod vf_wrappers {
    use core::cmp::Ordering;
    use core::{hint, ptr};

    #[rustc_const_stable_indirect]
    pub(crate) const unsafe fn ptr_metadata_slice__VeriFast_wrapper<T>(p: *const [T]) -> usize
    //@ req true;
    //@ ens result == p.len();
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        ptr::metadata(p)
    }

    #[rustc_const_unstable(feature = "const_binary_search", issue = "none")]
    pub(crate) const unsafe fn slice_get_unchecked_usize__VeriFast_wrapper<'a, T>(
        s: &'a [T],
        index: usize,
    ) -> &'a T
    /*@
    req 0 <= index &*& index < s.len() &*&
        [?q]lifetime_token('a) &*&
        [_](<T>.share('a, ?t, (strip_pointer_metadata(s as pointer) as *T) + index));
    @*/
    /*@
    ens [q]lifetime_token('a) &*&
        result == (strip_pointer_metadata(s as pointer) as *T) + index &*&
        [_](<T>.share('a, t, result)) &*&
        [_]ref_initialized(result);
    @*/
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        unsafe { s.get_unchecked(index) }
    }

    #[rustc_const_unstable(feature = "const_binary_search", issue = "none")]
    pub(crate) const unsafe fn call_cmp__VeriFast_wrapper<'a, 'b, T, F>(
        f: (&'b mut F,),
        elem: &'a T,
    ) -> Ordering
    where
        F: [const] FnMut(&'a T) -> Ordering,
    /*@
    req thread_token(?t) &*&
        *(f.0) |-> ?f0 &*& <F>.own(t, f0) &*&
        [_](<T>.share('a, t, elem)) &*& [_]ref_initialized(elem);
    @*/
    /*@
    ens thread_token(t) &*&
        *(f.0) |-> ?f1 &*& <F>.own(t, f1);
    @*/
    //@ on_unwind_ens thread_token(t) &*& *(f.0) |-> ?f1 &*& <F>.own(t, f1);
    //@ assume_correct
    {
        core::ops::FnMut::call_mut(f.0, (elem,))
    }

    #[rustc_const_unstable(feature = "const_binary_search", issue = "none")]
    pub(crate) const fn select_unpredictable_usize__VeriFast_wrapper(
        condition: bool,
        true_val: usize,
        false_val: usize,
    ) -> usize
    //@ req true;
    //@ ens result == if condition { true_val } else { false_val };
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        hint::select_unpredictable(condition, true_val, false_val)
    }

    #[rustc_const_unstable(feature = "const_binary_search", issue = "none")]
    pub(crate) const unsafe fn ordering_eq__VeriFast_wrapper(
        a: (&Ordering,),
        b: (&Ordering,),
    ) -> bool
    //@ req [?fa](*(a.0) |-> ?va) &*& <&'static std::cmp::Ordering>.own(?t, b.0) &*& [?fb]ref_initialized(b.0);
    //@ ens [fa](*(a.0) |-> va) &*& <&'static std::cmp::Ordering>.own(t, b.0) &*& [fb]ref_initialized(b.0);
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        *(a.0) == *(b.0)
    }

    #[rustc_const_stable_indirect]
    pub(crate) const unsafe fn slice_as_mut_ptr__VeriFast_wrapper<T>(s: &mut [T]) -> *mut T
    //@ req true;
    /*@
    ens result == strip_pointer_metadata(s as pointer) as *T &*&
        result != 0 &*& (result as usize) % std::mem::align_of::<T>() == 0;
    @*/
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        s as *mut [T] as *mut T
    }

    // Verified separately in `verifast-proofs/core/slice/rotate.rs/` with this exact contract.
    #[rustc_const_stable_indirect]
    pub(crate) const unsafe fn ptr_rotate__VeriFast_wrapper<T>(
        left: usize,
        mid: *mut T,
        right: usize,
    )
    /*@
    req exists::<pred(T)>(?elem_pred) &*&
        if std::mem::size_of::<T>() == 0 || left == 0 || right == 0 {
            true
        } else {
            (mid - left)[..left + right] |-> ?vs &*& foreach(vs, elem_pred)
        };
    @*/
    /*@
    ens if std::mem::size_of::<T>() == 0 || left == 0 || right == 0 {
            true
        } else {
            (mid - left)[..left + right] |-> ?vs1 &*&
            length(vs1) == left + right &*&
            foreach(vs1, elem_pred)
        };
    @*/
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        unsafe { core::slice::rotate::ptr_rotate(left, mid, right) }
    }

    #[rustc_const_stable_indirect]
    pub(crate) const unsafe fn ptr_swap_nonoverlapping__VeriFast_wrapper<T>(
        x: *mut T,
        y: *mut T,
        count: usize,
    )
    /*@
    req x[..count] |-> ?vs1 &*& y[..count] |-> ?vs2 &*&
        x != 0 &*& y != 0 &*&
        (x as usize) % std::mem::align_of::<T>() == 0 &*&
        (y as usize) % std::mem::align_of::<T>() == 0;
    @*/
    //@ ens x[..count] |-> vs2 &*& y[..count] |-> vs1;
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        unsafe { ptr::swap_nonoverlapping(x, y, count) }
    }
}

use core::{
    alloc, any, arch, array, ascii, borrow, cell, char, clone, cmp, convert, default, error, ffi,
    fmt, future, hash, hint, iter, marker, mem, net, num, ops, option, panicking, pin, prelude,
    primitive, ptr, range, result, simd, str, sync, task, time, ub_checks, unicode,
};

pub mod slice;
