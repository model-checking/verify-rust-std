#![no_core]
#![rustc_coherence_is_core]
#![register_tool(lint)]
#![allow(
    internal_features,
    dead_code,
    unused_imports,
    unused_variables,
    unused_mut,
    unused_features,
    unreachable_pub,
    missing_docs,
    missing_debug_implementations,
    deprecated
)]
#![feature(
    no_core,
    staged_api,
    rustc_attrs,
    prelude_import,
    lang_items,
    negative_impls,
    const_trait_impl,
    const_closures,
    const_default,
    const_cmp,
    const_iter,
    const_option_ops,
    const_result_trait_fn,
    const_clone,
    const_index,
    const_destruct,
    const_eval_select,
    const_select_unpredictable,
    fmt_arguments_from_str,
    trivial_clone,
    sized_type_properties,
    nonnull_provenance,
    ptr_metadata,
    ptr_cast_array,
    ptr_internals,
    slice_internals,
    slice_ptr_get,
    raw_slice_split,
    slice_index_methods,
    slice_range,
    slice_from_ptr_range,
    slice_pattern,
    one_sided_range,
    new_range_api,
    portable_simd,
    u8_split_ascii_whitespace,
    str_internals,
    trusted_len,
    trusted_random_access,
    trusted_fused,
    inplace_iteration,
    exact_size_is_empty,
    iter_advance_by,
    iter_next_chunk,
    iter_collect_into,
    try_trait_v2,
    core_intrinsics,
    intrinsics,
    ub_checks,
    cfg_ub_checks,
    unboxed_closures,
    fn_traits,
    min_specialization,
    specialization,
    never_type,
    array_into_iter_constructors,
    derive_const,
    stmt_expr_attributes,
    proc_macro_hygiene,
    doc_cfg,
    doc_notable_trait,
    allow_internal_unsafe,
    allow_internal_unstable,
    marker_trait_attr,
    with_negative_coherence,
    strict_provenance_lints,
    maybe_uninit_array_assume_init,
    maybe_uninit_slice,
    panic_internals,
    deref_pure_trait,
    impl_restriction,
    const_precise_live_drops,
    exact_div,
    unchecked_math,
    cold_path,
    select_unpredictable,
    hint_assert_unchecked,
    register_tool,
    rustc_private,
    cfg_select,
    range_inclusive_fields
)]
#![stable(feature = "rust1", since = "1.0.0")]

#[stable(feature = "rust1", since = "1.0.0")]
extern crate core;

#[stable(feature = "rust1", since = "1.0.0")]
pub mod local_prelude {
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::prelude::rust_2024::{
        AsMut, AsRef, Clone, Copy, DoubleEndedIterator, Drop, Eq, ExactSizeIterator, Extend, Fn,
        FnMut, FnOnce, From, FromIterator, Into, IntoIterator, Iterator, Option, Ord, PartialEq,
        PartialOrd, Result, Send, Sized, Sync, TryFrom, TryInto, Unpin, assert, assert_eq,
        assert_ne, cfg, column, compile_error, concat, debug_assert, debug_assert_eq,
        debug_assert_ne, env, file, format_args, include, include_bytes, include_str, line,
        matches, module_path, option_env, panic, stringify, todo, unimplemented, unreachable,
        write, writeln,
    };
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::option::Option::{None, Some};
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::mem::{align_of, size_of};
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::fmt::Debug;
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::prelude::rust_2024::derive;
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::result::Result::{Err, Ok};
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_default", issue = "143894")]
    pub const trait Default: Sized {
        #[stable(feature = "rust1", since = "1.0.0")]
        fn default() -> Self;
    }
}

#[prelude_import]
#[allow(unused)]
use local_prelude::*;

#[stable(feature = "rust1", since = "1.0.0")]
pub use core::{
    array, ascii, cell, clone, cmp, convert, fmt, hash, hint, intrinsics, iter, marker, mem, num,
    ops, option, panic, panicking, ptr, range, result, simd,
};

#[stable(feature = "rust1", since = "1.0.0")]
pub mod ub_checks {
    #[unstable(feature = "ub_checks", issue = "none")]
    pub use core::ub_checks::{
        check_language_ub, check_library_ub, is_valid_allocation_size,
        maybe_is_aligned, maybe_is_aligned_and_not_null, maybe_is_nonoverlapping,
    };

    #[macro_export]
    #[unstable(feature = "ub_checks", issue = "none")]
    macro_rules! assert_unsafe_precondition {
        ($kind:ident, $message:expr, ($($name:ident:$ty:ty = $arg:expr),*$(,)?) => $e:expr $(,)?) => {
            {
                #[rustc_no_mir_inline]
                #[inline]
                #[rustc_nounwind]
                #[track_caller]
                const fn precondition_check($($name:$ty),*) {
                    if !$e {
                        let msg = concat!("unsafe precondition(s) violated: ", $message,
                            "\n\nThis indicates a bug in the program. \
                            This Undefined Behavior check is optional, and cannot be relied on for safety.");
                        ::core::panicking::panic_nounwind_fmt(::core::fmt::Arguments::from_str(msg), false);
                    }
                }

                if ::core::ub_checks::$kind() { //~allow_dead_code
                    precondition_check($($arg,)*); //~allow_dead_code
                }
            }
        };
    }
    #[unstable(feature = "ub_checks", issue = "none")]
    pub use assert_unsafe_precondition;
}

pub mod slice;

/*@

// Trusted. VeriFast (patch 01) does not compare a hand-written `type_proj_def` with rustc; it gives the equation to the SMT solver. This one restates `type Output = T` of the `SliceIndex<[T]>` impl for `usize` (core, slice/index.rs).
type_proj_def for<T> <usize as std::slice::SliceIndex<[T]>>::Output = T;

lem array_share_split<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, mid: usize)
    req [_]array_share::<T>(k, t, p, n) &*& 0 <= mid &*& mid <= n;
    ens [_]array_share::<T>(k, t, p, mid) &*& [_]array_share::<T>(k, t, p + mid, n - mid);
{
    if mid == 0 {
        close array_share::<T>(k, t, p, 0);
        leak array_share::<T>(k, t, p, 0);
    } else {
        open array_share::<T>(k, t, p, n);
        array_share_split::<T>(k, t, p + 1, n - 1, mid - 1);
        close array_share::<T>(k, t, p, mid);
        leak array_share::<T>(k, t, p, mid);
    }
}

lem array_share_join<T>(k: lifetime_t, t: thread_id_t, p: *T, n1: usize, n2: usize)
    req [_]array_share::<T>(k, t, p, n1) &*& [_]array_share::<T>(k, t, p + n1, n2) &*&
        0 <= n1 &*& 0 <= n2;
    ens [_]array_share::<T>(k, t, p, n1 + n2);
{
    if n1 == 0 {
    } else {
        open array_share::<T>(k, t, p, n1);
        array_share_join::<T>(k, t, p + 1, n1 - 1, n2);
        close array_share::<T>(k, t, p, n1 + n2);
        leak array_share::<T>(k, t, p, n1 + n2);
    }
}

// The size of `[T; N]` under the bound of `std::array_type_size_bound`. The body is empty: patch 01 states this
// equation for an array type whose size is at most isize::MAX. A proof calls this lemma where it needs the equation,
// because the prover does not always apply the conditional axiom of patch 01 by itself.
lem array_size_of_typeid<T, N>()
    req 0 <= int_of_const(typeid(N)) &*& int_of_const(typeid(N)) * std::mem::size_of::<T>() <= isize::MAX;
    ens std::mem::size_of(typeid([T; N])) == int_of_const(typeid(N)) * std::mem::size_of(typeid(T));
{
}

lem array_share_to_chunks<T, N>(k: lifetime_t, t: thread_id_t, p: *T, n_chunks: usize)
    req [_]array_share::<T>(k, t, p, n_chunks * int_of_const(typeid(N))) &*&
        0 < int_of_const(typeid(N)) &*& 0 <= n_chunks &*& int_of_const(typeid(N)) * std::mem::size_of::<T>() <= isize::MAX;
    ens [_]array_share::<[T; N]>(k, t, p as *[T; N], n_chunks);
{
    array_size_of_typeid::<T, N>();
    let cn = int_of_const(typeid(N));
    let i = n_chunks;
    close array_share::<[T; N]>(k, t, (p as *[T; N]) + i, 0);
    leak array_share::<[T; N]>(k, t, (p as *[T; N]) + i, 0);
    while i > 0
        inv 0 <= i &*& i <= n_chunks &*&
            [_]array_share::<T>(k, t, p, i * cn) &*&
            [_]array_share::<[T; N]>(k, t, (p as *[T; N]) + i, n_chunks - i);
        decreases i;
    {
        mul_mono_l(0, i - 1, cn);
        mul_mono_l(i - 1, i, cn);
        array_share_split::<T>(k, t, p, i * cn, (i - 1) * cn);
        std::ptr_add_array_elem::<T, N>(p, i - 1);
        close std::Array_share::<T, N>()(k, t, (p as *[T; N]) + (i - 1));
        leak std::Array_share::<T, N>()(k, t, (p as *[T; N]) + (i - 1));
        close array_share::<[T; N]>(k, t, (p as *[T; N]) + (i - 1), n_chunks - (i - 1));
        leak array_share::<[T; N]>(k, t, (p as *[T; N]) + (i - 1), n_chunks - (i - 1));
        i = i - 1;
    }
}

lem chunks_to_array_share<T, N>(k: lifetime_t, t: thread_id_t, p: *[T; N], n_chunks: usize)
    req [_]array_share::<[T; N]>(k, t, p, n_chunks) &*&
        0 <= int_of_const(typeid(N)) &*& 0 <= n_chunks &*& int_of_const(typeid(N)) * std::mem::size_of::<T>() <= isize::MAX;
    ens [_]array_share::<T>(k, t, p as *T, n_chunks * int_of_const(typeid(N)));
{
    array_size_of_typeid::<T, N>();
    let cn = int_of_const(typeid(N));
    if n_chunks == 0 {
        close array_share::<T>(k, t, p as *T, 0);
        leak array_share::<T>(k, t, p as *T, 0);
    } else {
        open array_share::<[T; N]>(k, t, p, n_chunks);
        open std::Array_share::<T, N>()(k, t, p);
        chunks_to_array_share::<T, N>(k, t, p + 1, n_chunks - 1);
        std::ptr_add_array_elem::<T, N>(p as *T, 1);
        mul_mono_l(0, n_chunks - 1, cn);
        array_share_join::<T>(k, t, p as *T, cn, (n_chunks - 1) * cn);
    }
}

lem foreach_unappend_own<T>(xs: list<T>, ys: list<T>, t: thread_id_t)
    req foreach(append(xs, ys), own::<T>(t));
    ens foreach(xs, own::<T>(t)) &*& foreach(ys, own::<T>(t));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            open foreach(append(xs, ys), own::<T>(t));
            foreach_unappend_own::<T>(xs0, ys, t);
        }
    }
    close foreach(xs, own::<T>(t));
}

lem foreach_append_own<T>(xs: list<T>, ys: list<T>, t: thread_id_t)
    req foreach(xs, own::<T>(t)) &*& foreach(ys, own::<T>(t));
    ens foreach(append(xs, ys), own::<T>(t));
{
    open foreach(xs, own::<T>(t));
    match xs {
        nil => {}
        cons(x, xs0) => {
            foreach_append_own::<T>(xs0, ys, t);
            close foreach(append(xs, ys), own::<T>(t));
        }
    }
}

lem array_split_own<T>(t: thread_id_t, p: *T, n: usize, mid: usize)
    req array::<T>(p, n, ?elems) &*& foreach(elems, own::<T>(t)) &*& 0 <= mid &*& mid <= n;
    ens array::<T>(p, mid, take(mid, elems)) &*& foreach(take(mid, elems), own::<T>(t)) &*&
        array::<T>(p + mid, n - mid, drop(mid, elems)) &*& foreach(drop(mid, elems), own::<T>(t));
{
    array_split::<T>(p, mid);
    append_take_drop_n(elems, mid);
    foreach_unappend_own::<T>(take(mid, elems), drop(mid, elems), t);
}

lem array_join_own<T>(t: thread_id_t, p: *T, n1: usize, n2: usize)
    req array::<T>(p, n1, ?e1) &*& foreach(e1, own::<T>(t)) &*&
        array::<T>(p + n1, n2, ?e2) &*& foreach(e2, own::<T>(t));
    ens array::<T>(p, n1 + n2, append(e1, e2)) &*& foreach(append(e1, e2), own::<T>(t));
{
    array_join::<T>(p);
    foreach_append_own::<T>(e1, e2, t);
}

lem array_to_chunks_own<T, N>(t: thread_id_t, p: *T, n_chunks: usize)
    req array::<T>(p, n_chunks * int_of_const(typeid(N)), ?elems) &*&
        foreach(elems, own::<T>(t)) &*&
        0 <= int_of_const(typeid(N)) &*& 0 <= n_chunks &*& int_of_const(typeid(N)) * std::mem::size_of::<T>() <= isize::MAX;
    ens array::<[T; N]>(p as *[T; N], n_chunks, ?chunks) &*&
        foreach(chunks, own::<[T; N]>(t));
{
    array_size_of_typeid::<T, N>();
    let cn = int_of_const(typeid(N));
    let i = n_chunks;
    close array::<[T; N]>( (p as *[T; N]) + i, 0, nil);
    close foreach(nil, own::<[T; N]>(t));
    while i > 0
        inv 0 <= i &*& i <= n_chunks &*&
            array::<T>(p, i * cn, ?rem) &*& foreach(rem, own::<T>(t)) &*&
            array::<[T; N]>((p as *[T; N]) + i, n_chunks - i, ?built) &*&
            foreach(built, own::<[T; N]>(t));
        decreases i;
    {
        mul_mono_l(0, i - 1, cn);
        mul_mono_l(i - 1, i, cn);
        array_split_own::<T>(t, p, i * cn, (i - 1) * cn);
        let tail_elems = drop((i - 1) * cn, rem);
        std::ptr_add_array_elem::<T, N>(p, i - 1);
        array_to_Array::<T, N>((p as *[T; N]) + (i - 1));
        let chunk = Array_of_elems::<T, N>(tail_elems);
        std::Array_elems_Array_of_elems::<T, N>(tail_elems);
        close std::Array_own::<T, N>()(t, chunk);
        close own::<[T; N]>(t)(chunk);
        close array::<[T; N]>((p as *[T; N]) + (i - 1), n_chunks - (i - 1), cons(chunk, built));
        close foreach(cons(chunk, built), own::<[T; N]>(t));
        i = i - 1;
    }
    open array::<T>(p, 0, ?empty_rem);
    open foreach(empty_rem, own::<T>(t));
}

lem chunks_to_array_own<T, N>(t: thread_id_t, p: *[T; N], n_chunks: usize)
    req array::<[T; N]>(p, n_chunks, ?chunks) &*&
        foreach(chunks, own::<[T; N]>(t)) &*&
        0 <= int_of_const(typeid(N)) &*& 0 <= n_chunks &*& int_of_const(typeid(N)) * std::mem::size_of::<T>() <= isize::MAX;
    ens array::<T>(p as *T, n_chunks * int_of_const(typeid(N)), ?elems) &*&
        foreach(elems, own::<T>(t));
{
    array_size_of_typeid::<T, N>();
    let cn = int_of_const(typeid(N));
    if n_chunks == 0 {
        open array::<[T; N]>(p, 0, chunks);
        open foreach(chunks, own::<[T; N]>(t));
        close array::<T>(p as *T, 0, nil);
        close foreach(nil, own::<T>(t));
    } else {
        open array::<[T; N]>(p, n_chunks, chunks);
        open foreach(chunks, own::<[T; N]>(t));
        let chunk = head(chunks);
        open own::<[T; N]>(t)(chunk);
        open std::Array_own::<T, N>()(t, chunk);
        std::Array_elems_length::<T, N>(chunk);
        Array_to_array::<T, N>(p);
        chunks_to_array_own::<T, N>(t, p + 1, n_chunks - 1);
        std::ptr_add_array_elem::<T, N>(p as *T, 1);
        mul_mono_l(0, n_chunks - 1, cn);
        array_join_own::<T>(t, p as *T, cn, (n_chunks - 1) * cn);
    }
}

lem mul_dist_r(x: i32, y: i32, c: i32)
    req 0 <= c;
    ens (x + y) * c == x * c + y * c;
{
    let k = 0;
    while k < c
        inv 0 <= k &*& k <= c &*& (x + y) * k == x * k + y * k;
        decreases c - k;
    {
        k = k + 1;
    }
}

lem mul_assoc(a: i32, b: i32, c: i32)
    req 0 <= a &*& 0 <= c;
    ens a * (b * c) == (a * b) * c;
{
    let i = 0;
    while i < a
        inv 0 <= i &*& i <= a &*& i * (b * c) == (i * b) * c;
        decreases a - i;
    {
        mul_dist_r(i * b, b, c);
        i = i + 1;
    }
}

lem mul_le_isize_max_div(size: usize, len: usize)
    req 0 <= size &*& 0 <= len &*& len * size <= isize::MAX;
    ens size == 0 || len <= isize::MAX / size;
{
    if size > 0 {
        div_rem_nonneg(isize::MAX, size);
        if len > isize::MAX / size {
            mul_mono_l(isize::MAX / size + 1, len, size);
        }
    }
}

@*/

/*@

lem slice_full_borrow_split<T>(k: lifetime_t, q: real, t: thread_id_t, s: *[T], l: *[T], r: *[T], mid: usize)
    nonghost_callers_only
    req full_borrow(k, <[T]>.full_borrow_content(t, s)) &*& [q]lifetime_token(k) &*&
        0 <= mid &*& mid <= s.len() &*&
        (strip_pointer_metadata(l as pointer) as *T) == (strip_pointer_metadata(s as pointer) as *T) &*&
        l.len() == mid &*&
        (strip_pointer_metadata(r as pointer) as *T) == (strip_pointer_metadata(s as pointer) as *T) + mid &*&
        r.len() == s.len() - mid;
    ens full_borrow(k, <[T]>.full_borrow_content(t, l)) &*&
        full_borrow(k, <[T]>.full_borrow_content(t, r)) &*&
        [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong(k, <[T]>.full_borrow_content(t, s), q);
    open slice_full_borrow_content::<T>(t, s)();
    let p = strip_pointer_metadata(s as pointer) as *T;
    let n = s.len();
    array_split_own::<T>(t, p, n, mid);
    close slice_full_borrow_content::<T>(t, l)();
    close slice_full_borrow_content::<T>(t, r)();
    close sep(<[T]>.full_borrow_content(t, l), <[T]>.full_borrow_content(t, r))();
    {
        pred Ctx() = true;
        close Ctx();
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sep(<[T]>.full_borrow_content(t, l), <[T]>.full_borrow_content(t, r)), klong, <[T]>.full_borrow_content(t, s))() {
            open Ctx();
            open sep(<[T]>.full_borrow_content(t, l), <[T]>.full_borrow_content(t, r))();
            open slice_full_borrow_content::<T>(t, l)();
            open slice_full_borrow_content::<T>(t, r)();
            array_join_own::<T>(t, p, mid, n - mid);
            close slice_full_borrow_content::<T>(t, s)();
        } {
            close_full_borrow_strong(klong, <[T]>.full_borrow_content(t, s), sep(<[T]>.full_borrow_content(t, l), <[T]>.full_borrow_content(t, r)));
        }
    }
    full_borrow_mono(klong, k, sep(<[T]>.full_borrow_content(t, l), <[T]>.full_borrow_content(t, r)));
    full_borrow_split(k, <[T]>.full_borrow_content(t, l), <[T]>.full_borrow_content(t, r));
}

lem slice_full_borrow_to_chunks<T, N>(k: lifetime_t, q: real, t: thread_id_t, s: *[T], c: *[[T; N]])
    nonghost_callers_only
    req full_borrow(k, <[T]>.full_borrow_content(t, s)) &*& [q]lifetime_token(k) &*&
        0 < int_of_const(typeid(N)) &*& 0 <= c.len() &*& int_of_const(typeid(N)) * std::mem::size_of::<T>() <= isize::MAX &*&
        s.len() == c.len() * int_of_const(typeid(N)) &*&
        (strip_pointer_metadata(c as pointer) as *[T; N]) == ((strip_pointer_metadata(s as pointer) as *T) as *[T; N]);
    ens full_borrow(k, <[[T; N]]>.full_borrow_content(t, c)) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong(k, <[T]>.full_borrow_content(t, s), q);
    open slice_full_borrow_content::<T>(t, s)();
    let p = strip_pointer_metadata(s as pointer) as *T;
    let nc = c.len();
    array_to_chunks_own::<T, N>(t, p, nc);
    close slice_full_borrow_content::<[T; N]>(t, c)();
    {
        pred Ctx() = true;
        close Ctx();
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, <[[T; N]]>.full_borrow_content(t, c), klong, <[T]>.full_borrow_content(t, s))() {
            open Ctx();
            open slice_full_borrow_content::<[T; N]>(t, c)();
            chunks_to_array_own::<T, N>(t, p as *[T; N], nc);
            close slice_full_borrow_content::<T>(t, s)();
        } {
            close_full_borrow_strong(klong, <[T]>.full_borrow_content(t, s), <[[T; N]]>.full_borrow_content(t, c));
        }
    }
    full_borrow_mono(klong, k, <[[T; N]]>.full_borrow_content(t, c));
}

lem chunks_full_borrow_to_slice<T, N>(k: lifetime_t, q: real, t: thread_id_t, c: *[[T; N]], s: *[T])
    nonghost_callers_only
    req full_borrow(k, <[[T; N]]>.full_borrow_content(t, c)) &*& [q]lifetime_token(k) &*&
        0 <= int_of_const(typeid(N)) &*& 0 <= c.len() &*& int_of_const(typeid(N)) * std::mem::size_of::<T>() <= isize::MAX &*&
        s.len() == c.len() * int_of_const(typeid(N)) &*&
        (strip_pointer_metadata(s as pointer) as *T) == ((strip_pointer_metadata(c as pointer) as *[T; N]) as *T);
    ens full_borrow(k, <[T]>.full_borrow_content(t, s)) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong(k, <[[T; N]]>.full_borrow_content(t, c), q);
    open slice_full_borrow_content::<[T; N]>(t, c)();
    let cp = strip_pointer_metadata(c as pointer) as *[T; N];
    let nc = c.len();
    chunks_to_array_own::<T, N>(t, cp, nc);
    close slice_full_borrow_content::<T>(t, s)();
    {
        pred Ctx() = true;
        close Ctx();
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, <[T]>.full_borrow_content(t, s), klong, <[[T; N]]>.full_borrow_content(t, c))() {
            open Ctx();
            open slice_full_borrow_content::<T>(t, s)();
            array_to_chunks_own::<T, N>(t, cp as *T, nc);
            close slice_full_borrow_content::<[T; N]>(t, c)();
        } {
            close_full_borrow_strong(klong, <[[T; N]]>.full_borrow_content(t, c), <[T]>.full_borrow_content(t, s));
        }
    }
    full_borrow_mono(klong, k, <[T]>.full_borrow_content(t, s));
}

lem slice_full_borrow_to_array<T, N>(k: lifetime_t, q: real, t: thread_id_t, s: *[T], a: *[T; N])
    nonghost_callers_only
    req full_borrow(k, <[T]>.full_borrow_content(t, s)) &*& [q]lifetime_token(k) &*&
        s.len() == int_of_const(typeid(N)) &*&
        a == ((strip_pointer_metadata(s as pointer) as *T) as *[T; N]);
    ens full_borrow(k, <[T; N]>.full_borrow_content(t, a)) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong(k, <[T]>.full_borrow_content(t, s), q);
    open slice_full_borrow_content::<T>(t, s)();
    let p = strip_pointer_metadata(s as pointer) as *T;
    assert array::<T>(p, int_of_const(typeid(N)), ?elems);
    array_to_Array::<T, N>(a);
    let arr = Array_of_elems::<T, N>(elems);
    std::Array_elems_Array_of_elems::<T, N>(elems);
    close std::Array_own::<T, N>()(t, arr);
    close std::Array_full_borrow_content::<T, N>(t, a)();
    {
        pred Ctx() = true;
        close Ctx();
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, <[T; N]>.full_borrow_content(t, a), klong, <[T]>.full_borrow_content(t, s))() {
            open Ctx();
            open std::Array_full_borrow_content::<T, N>(t, a)();
            assert *a |-> ?arr1;
            open std::Array_own::<T, N>()(t, arr1);
            std::Array_elems_length::<T, N>(arr1);
            Array_to_array::<T, N>(a);
            close slice_full_borrow_content::<T>(t, s)();
        } {
            close_full_borrow_strong(klong, <[T]>.full_borrow_content(t, s), <[T; N]>.full_borrow_content(t, a));
        }
    }
    full_borrow_mono(klong, k, <[T; N]>.full_borrow_content(t, a));
}


lem empty_slice_full_borrow<T>(k: lifetime_t, t: thread_id_t, s: *[T])
    nonghost_callers_only
    req s.len() == 0 &*&
        pointer_within_limits(strip_pointer_metadata(s as pointer) as *T) == true;
    ens full_borrow(k, <[T]>.full_borrow_content(t, s));
{
    let p = strip_pointer_metadata(s as pointer) as *T;
    close array::<T>(p, 0, nil);
    close foreach(nil, own::<T>(t));
    close slice_full_borrow_content::<T>(t, s)();
    borrow(k, <[T]>.full_borrow_content(t, s));
    leak borrow_end_token(k, <[T]>.full_borrow_content(t, s));
}

lem drop_cons_nth<T>(i: i32, xs: list<T>)
    req 0 <= i &*& i < length(xs);
    ens drop(i, xs) == cons(nth(i, xs), drop(i + 1, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i == 0 {
            } else {
                drop_cons_nth::<T>(i - 1, t);
            }
        }
    }
}

lem drop_length_nil<T>(xs: list<T>)
    req true;
    ens drop(length(xs), xs) == nil;
{
    match xs {
        nil => {}
        cons(h, t) => {
            drop_length_nil::<T>(t);
        }
    }
}

lem array_append_one<T>(p: *T, n: usize, elems: list<T>, v: T)
    req array::<T>(p, n, elems) &*& *(p + n) |-> v &*& 0 <= n;
    ens array::<T>(p, n + 1, append(elems, cons(v, nil)));
{
    points_to_limits(p + n);
    close array::<T>(p + n + 1, 0, nil);
    close array::<T>(p + n, 1, cons(v, nil));
    array_join::<T>(p);
}

lem array__split_first<T>(p: *T, n: usize)
    req array_::<T>(p, n, ?elems) &*& 0 < n;
    ens *p |-?-> head(elems) &*& array_::<T>(p + 1, n - 1, tail(elems));
{
    open array_::<T>(p, n, elems);
}

lem foreach_append_one_own<T>(t: thread_id_t, xs: list<T>, x: T)
    req foreach(xs, own::<T>(t)) &*& <T>.own(t, x);
    ens foreach(append(xs, cons(x, nil)), own::<T>(t));
{
    close own::<T>(t)(x);
    close foreach(nil, own::<T>(t));
    close foreach(cons(x, nil), own::<T>(t));
    foreach_append_own::<T>(xs, cons(x, nil), t);
}


// The validity facts of the suffix `r` of a valid slice `s` (the second half of `s.split_at(mid)` /
// `s.split_at_mut(mid)`), derived from those of `s` (as given by `std::slice_share_valid` etc.).
lem slice_suffix_valid<T>(s: *[T], mid: usize, r: *[T])
    req (strip_pointer_metadata(s as pointer) as *T) != 0 &*&
        (strip_pointer_metadata(s as pointer) as *T) as usize % std::mem::align_of::<T>() == 0 &*&
        0 <= std::mem::size_of::<T>() &*& 0 < std::mem::align_of::<T>() &*&
        0 <= s.len() &*& s.len() <= usize::MAX &*&
        s.len() * std::mem::size_of::<T>() <= isize::MAX &*&
        pointer_within_limits(strip_pointer_metadata(s as pointer) as *T) == true &*&
        pointer_within_limits((strip_pointer_metadata(s as pointer) as *T) + s.len()) == true &*&
        0 <= mid &*& mid <= s.len() &*&
        (strip_pointer_metadata(r as pointer) as *T) == (strip_pointer_metadata(s as pointer) as *T) + mid &*&
        r.len() == s.len() - mid;
    ens (strip_pointer_metadata(r as pointer) as *T) != 0 &*&
        (strip_pointer_metadata(r as pointer) as *T) as usize % std::mem::align_of::<T>() == 0 &*&
        0 <= std::mem::size_of::<T>() &*& 0 < std::mem::align_of::<T>() &*&
        0 <= r.len() &*& r.len() <= usize::MAX &*&
        r.len() * std::mem::size_of::<T>() <= isize::MAX &*&
        pointer_within_limits(strip_pointer_metadata(r as pointer) as *T) == true &*&
        pointer_within_limits((strip_pointer_metadata(r as pointer) as *T) + r.len()) == true;
{
    let sp = strip_pointer_metadata(s as pointer) as *T;
    std::ptr_within_limits_subrange::<T>(sp, s.len(), mid);
    mul_mono_l(s.len() - mid, s.len(), std::mem::size_of::<T>());
}

lem close_slice_ref_own<'a, T>(t: thread_id_t, s: &'a [T])
    req [?f]array_share::<T>('a, t, strip_pointer_metadata(s as pointer) as *T, s.len());
    ens <&'a [T]>.own(t, s);
{
    close [f]slice_share::<T>()('a, t, s);
    leak [f]slice_share::<T>()('a, t, s);
    std::close_ref_own_unsized::<'a, [T]>(t, s);
}


lem mod_mul_zero(q: i32, d: i32)
    req 0 <= q &*& 0 < d;
    ens (q * d) % d == 0 &*& (q * d) / d == q;
{
    mul_mono_l(0, q, d);
    div_rem_nonneg_unique(q * d, d, q, 0);
}

lem div_mod_add_zero(a: i32, b: i32, g: i32)
    req 0 <= a &*& 0 < b &*& 0 < g &*& b % g == 0 &*& (a % b) % g == 0;
    ens a % g == 0;
{
    div_rem_nonneg(a, b);
    div_rem_nonneg(b, g);
    div_rem_nonneg(a % b, g);
    let qab = a / b;
    let qbg = b / g;
    let qrg = (a % b) / g;
    mul_assoc(qab, qbg, g);
    mul_dist_r(qab * qbg, qrg, g);
    mul_mono_l(0, qab, qbg);
    mod_mul_zero(qab * qbg + qrg, g);
}

lem align_to_offsets_arith(n: usize, st: usize, su: usize, g: usize)
    req 0 <= n &*& 0 < st &*& 0 < su &*& 0 < g &*&
        st % g == 0 &*& su % g == 0 &*&
        n * st <= isize::MAX;
    ens (su / g) > 0 &*& (st / g) > 0 &*&
        0 <= (n % (su / g)) &*& (n % (su / g)) <= n &*&
        ((n / (su / g)) * (st / g)) * su == (n - (n % (su / g))) * st &*&
        ((n / (su / g)) * (st / g)) * su <= isize::MAX &*&
        0 <= ((n / (su / g)) * (st / g)) &*&
        ((n / (su / g)) * (st / g)) <= isize::MAX;
{
    div_rem_nonneg(st, g);
    div_rem_nonneg(su, g);
    let ts = su / g;
    let us = st / g;
    if ts == 0 {
        // ts * g == 0 == su, contradiction with su > 0
    }
    if us == 0 {
        // us * g == 0 == st, contradiction with st > 0
    }
    div_rem_nonneg(n, ts);
    let q = n / ts;
    let r = n % ts;
    mul_mono_l(0, q, ts);
    // Show (q * us) * su == (q * ts) * st:
    // us * su == us * (ts * g) == (us * ts) * g == (ts * us) * g == ts * (us * g) == ts * st
    mul_assoc(us, ts, g);
    mul_assoc(ts, us, g);
    mul_assoc(q, us, su);
    mul_assoc(q, ts, st);
    // Show (q * ts) * st <= n * st <= isize::MAX
    mul_mono_l(n - r, n, st);
    // Show q * us <= (q * us) * su <= isize::MAX
    mul_mono_l(0, q, us);
    mul_mono_l(1, su, q * us);
}

lem slice_full_borrow_split_align_to<T, U>(k: lifetime_t, q: real, t: thread_id_t, rest: *[T], middle: *[U], suffix: *[T], mid_t_len: usize)
    nonghost_callers_only
    req [_]std::align_to_mut_sound::<T, U>() &*&
        full_borrow(k, <[T]>.full_borrow_content(t, rest)) &*& [q]lifetime_token(k) &*&
        0 < std::mem::size_of::<T>() &*& 0 < std::mem::size_of::<U>() &*&
        0 <= mid_t_len &*& mid_t_len <= rest.len() &*&
        (strip_pointer_metadata(middle as pointer) as *U) == ((strip_pointer_metadata(rest as pointer) as *T) as *U) &*&
        ((strip_pointer_metadata(rest as pointer) as *T) as usize) % std::mem::align_of::<U>() == 0 &*&
        middle.len() * std::mem::size_of::<U>() == mid_t_len * std::mem::size_of::<T>() &*&
        (strip_pointer_metadata(suffix as pointer) as *T) == (strip_pointer_metadata(rest as pointer) as *T) + mid_t_len &*&
        suffix.len() == rest.len() - mid_t_len;
    ens full_borrow(k, <[U]>.full_borrow_content(t, middle)) &*&
        full_borrow(k, <[T]>.full_borrow_content(t, suffix)) &*&
        [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong(k, <[T]>.full_borrow_content(t, rest), q);
    open slice_full_borrow_content::<T>(t, rest)();
    let p = strip_pointer_metadata(rest as pointer) as *T;
    let n = rest.len();
    array_split_own::<T>(t, p, n, mid_t_len);
    std::transmute_array_own_to_u::<T, U>(t, p, mid_t_len, middle.len());
    close slice_full_borrow_content::<U>(t, middle)();
    close slice_full_borrow_content::<T>(t, suffix)();
    close sep(<[U]>.full_borrow_content(t, middle), <[T]>.full_borrow_content(t, suffix))();
    {
        pred Ctx() = [_]std::align_to_mut_sound::<T, U>();
        close Ctx();
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sep(<[U]>.full_borrow_content(t, middle), <[T]>.full_borrow_content(t, suffix)), klong, <[T]>.full_borrow_content(t, rest))() {
            open Ctx();
            open sep(<[U]>.full_borrow_content(t, middle), <[T]>.full_borrow_content(t, suffix))();
            open slice_full_borrow_content::<U>(t, middle)();
            open slice_full_borrow_content::<T>(t, suffix)();
            std::transmute_array_own_to_t::<T, U>(t, p, mid_t_len, middle.len());
            array_join_own::<T>(t, p, mid_t_len, n - mid_t_len);
            close slice_full_borrow_content::<T>(t, rest)();
        } {
            close_full_borrow_strong(klong, <[T]>.full_borrow_content(t, rest), sep(<[U]>.full_borrow_content(t, middle), <[T]>.full_borrow_content(t, suffix)));
        }
    }
    full_borrow_mono(klong, k, sep(<[U]>.full_borrow_content(t, middle), <[T]>.full_borrow_content(t, suffix)));
    full_borrow_split(k, <[U]>.full_borrow_content(t, middle), <[T]>.full_borrow_content(t, suffix));
}


lem close_array_ref_own<'a, T, N>(t: thread_id_t, a: &'a [T; N])
    req [_]array_share::<T>('a, t, a as *T, int_of_const(typeid(N)));
    ens <&'a [T; N]>.own(t, a);
{
    close std::Array_share::<T, N>()('a, t, a);
    leak std::Array_share::<T, N>()('a, t, a);
    std::close_ref_own_unsized::<'a, [T; N]>(t, a);
}

lem slice_full_borrow_to_prefix_array<T, N>(k: lifetime_t, q: real, t: thread_id_t, s: *[T], a: *[T; N])
    nonghost_callers_only
    req full_borrow(k, <[T]>.full_borrow_content(t, s)) &*& [q]lifetime_token(k) &*&
        int_of_const(typeid(N)) <= s.len() &*&
        a == ((strip_pointer_metadata(s as pointer) as *T) as *[T; N]);
    ens full_borrow(k, <[T; N]>.full_borrow_content(t, a)) &*& [q]lifetime_token(k);
{
    let cn = int_of_const(typeid(N));
    std::array_type_layout::<T, N>();
    let klong = open_full_borrow_strong(k, <[T]>.full_borrow_content(t, s), q);
    open slice_full_borrow_content::<T>(t, s)();
    let p = strip_pointer_metadata(s as pointer) as *T;
    let n = s.len();
    array_split_own::<T>(t, p, n, cn);
    assert array::<T>(p, cn, ?elems1);
    assert array::<T>(p + cn, n - cn, ?elems2);
    array_to_Array::<T, N>(a);
    let arr = Array_of_elems::<T, N>(elems1);
    std::Array_elems_Array_of_elems::<T, N>(elems1);
    close std::Array_own::<T, N>()(t, arr);
    close std::Array_full_borrow_content::<T, N>(t, a)();
    {
        pred Ctx() = array::<T>(p + cn, n - cn, ?e2) &*& foreach(e2, own::<T>(t));
        close Ctx();
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, <[T; N]>.full_borrow_content(t, a), klong, <[T]>.full_borrow_content(t, s))() {
            open Ctx();
            open std::Array_full_borrow_content::<T, N>(t, a)();
            assert *a |-> ?arr1;
            open std::Array_own::<T, N>()(t, arr1);
            std::Array_elems_length::<T, N>(arr1);
            Array_to_array::<T, N>(a);
            array_join_own::<T>(t, p, cn, n - cn);
            close slice_full_borrow_content::<T>(t, s)();
        } {
            close_full_borrow_strong(klong, <[T]>.full_borrow_content(t, s), <[T; N]>.full_borrow_content(t, a));
        }
    }
    full_borrow_mono(klong, k, <[T; N]>.full_borrow_content(t, a));
}

lem chunk_round_down_arith(len: usize, cn: usize)
    req 0 <= len &*& 0 < cn;
    ens 0 <= (len / cn) * cn &*& (len / cn) * cn <= len &*& ((len / cn) * cn) % cn == 0 &*& ((len / cn) * cn) / cn == len / cn;
{
    div_rem_nonneg(len, cn);
    let q = len / cn;
    mul_mono_l(0, q, cn);
    mod_mul_zero(q, cn);
}

lem ptr_within_limits_flatten<T, N>(p: *[T; N], len: usize)
    req pointer_within_limits(ptr_add_(p as pointer, len, typeid([T; N])) as *_) == true &*&
        0 <= len &*& 0 <= int_of_const(typeid(N)) &*& 0 <= std::mem::size_of::<T>() &*&
        int_of_const(typeid(N)) * std::mem::size_of::<T>() <= isize::MAX;
    ens pointer_within_limits((p as *T) + (len * int_of_const(typeid(N)))) == true;
{
    std::array_type_layout::<T, N>();
    array_size_of_typeid::<T, N>();
    mul_assoc(len, int_of_const(typeid(N)), std::mem::size_of::<T>());
}

lem flatten_non_zst_arith(len: usize, cn: usize, sz: usize)
    req 0 <= len &*& 0 <= cn &*& 0 < sz &*& len * (cn * sz) <= isize::MAX;
    ens 0 <= len * cn &*& (len * cn) * sz <= isize::MAX &*& len * cn <= usize::MAX;
{
    mul_assoc(len, cn, sz);
    mul_mono_l(0, len, cn);
    mul_mono_l(1, sz, len * cn);
}


// Trusted, like the `type_proj_def` above. This one restates `type Item = &'a T` of the stub iterator's `Iterator` impl (verified/slice/iter.rs).
type_proj_def for<'a, T> <slice::iter::Iter<'a, T> as std::iter::Iterator>::Item = &'a T;

pred_ctor slice_iter_view_impl<'a, T>()(it: slice::iter::Iter<'a, T>, base: pointer, elem_sz: usize, idx: usize, len: usize) =
    strip_pointer_metadata(it.slice as pointer) == base &*&
    elem_sz == std::mem::size_of::<T>() &*&
    it.idx == idx &*&
    it.back == len &*&
    it.slice.len() == len;

type_pred_def for<'a, T> <slice::iter::Iter<'a, T>>.slice_iter_view = slice_iter_view_impl::<'a, T>;

pred_ctor ref_ptr_impl<'a, T>()(r: &'a T, p: pointer) = (r as pointer) == p;

type_pred_def for<'a, T> <&'a T>.ref_ptr = ref_ptr_impl::<'a, T>;

lem take_succ_append<T>(xs: list<T>, i: usize)
    req 0 <= i &*& i < length(xs);
    ens take(i + 1, xs) == append(take(i, xs), cons(nth(i, xs), nil));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                take_succ_append(t, i - 1);
            }
        }
    }
}

lem list_all_in_bounds_append_one<I>(xs: list<I>, x: I, len: usize)
    req std::list_all_in_bounds::<I>(xs, len) == true &*& std::slice_index_in_bounds::<I>(x, len) == true;
    ens std::list_all_in_bounds::<I>(append(xs, cons(x, nil)), len) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            list_all_in_bounds_append_one::<I>(t, x, len);
        }
    }
}

lem list_no_overlap_with_append_one<I>(x: I, ys: list<I>, y: I)
    req std::list_no_overlap_with::<I>(x, ys) == true &*& !std::slice_index_overlapping::<I>(x, y);
    ens std::list_no_overlap_with::<I>(x, append(ys, cons(y, nil))) == true;
{
    match ys {
        nil => {}
        cons(h, t) => {
            list_no_overlap_with_append_one::<I>(x, t, y);
        }
    }
}

lem list_no_overlap_from_append_one<I>(p0: I, rest: list<I>, x: I)
    req std::list_no_overlap_from::<I>(p0, rest) == true &*& !std::slice_index_overlapping::<I>(x, p0);
    ens std::list_no_overlap_from::<I>(p0, append(rest, cons(x, nil))) == true;
{
    match rest {
        nil => {}
        cons(h, t) => {
            list_no_overlap_from_append_one::<I>(p0, t, x);
        }
    }
}

lem list_pairwise_disjoint_append_one<I>(xs: list<I>, x: I)
    req std::list_pairwise_disjoint::<I>(xs) == true &*& std::list_no_overlap_with::<I>(x, xs) == true;
    ens std::list_pairwise_disjoint::<I>(append(xs, cons(x, nil))) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            list_no_overlap_from_append_one::<I>(h, t, x);
            list_pairwise_disjoint_append_one::<I>(t, x);
        }
    }
}


lem copy_foreach_dup<T>(t: thread_id_t, vs: list<T>)
    req foreach(vs, own::<T>(t));
    ens foreach(vs, own::<T>(t)) &*& foreach(vs, own::<T>(t));
{
    match vs {
        nil => {
            open foreach(nil, own::<T>(t));
            close foreach(nil, own::<T>(t));
            close foreach(nil, own::<T>(t));
        }
        cons(h, tl) => {
            open foreach(cons(h, tl), own::<T>(t));
            std::copy_own_dup::<T>(t, h);
            copy_foreach_dup::<T>(t, tl);
            close foreach(cons(h, tl), own::<T>(t));
            close foreach(cons(h, tl), own::<T>(t));
        }
    }
}

lem copy_foreach_drop<T>(t: thread_id_t, vs: list<T>)
    req foreach(vs, own::<T>(t));
    ens true;
{
    match vs {
        nil => { open foreach(nil, own::<T>(t)); }
        cons(h, tl) => {
            open foreach(cons(h, tl), own::<T>(t));
            leak own::<T>(t)(h);
            copy_foreach_drop::<T>(t, tl);
        }
    }
}

fix bytes_encode_elems<T>(bs: list<option<u8>>, vs: list<T>) -> bool {
    match vs {
        nil => bs == nil,
        cons(v, vs0) =>
            std::mem::size_of::<T>() <= length(bs) &&
            of_u8s_::<T>(take(std::mem::size_of::<T>(), bs)) == some(v) &&
            bytes_encode_elems::<T>(drop(std::mem::size_of::<T>(), bs), vs0)
    }
}

lem align_ptr_add_step<T>(p: *T)
    req 0 <= (p as usize) &*& 0 <= std::mem::size_of::<T>() &*&
        (p as usize) % std::mem::align_of::<T>() == 0 &*&
        0 < std::mem::align_of::<T>() &*&
        std::mem::size_of::<T>() % std::mem::align_of::<T>() == 0;
    ens 0 <= ((p + 1) as usize) &*& ((p + 1) as usize) % std::mem::align_of::<T>() == 0;
{
    let a = std::mem::align_of::<T>();
    let s = std::mem::size_of::<T>();
    div_rem_nonneg(p as usize, a);
    div_rem_nonneg(s, a);
    let qp = (p as usize) / a;
    let qs = s / a;
    mul_dist_r(qp, qs, a);
    mod_mul_zero(qp + qs, a);
}

lem align_ptr_add<T>(p: *T, k: usize)
    req 0 <= k &*& 0 <= (p as usize) &*& 0 <= std::mem::size_of::<T>() &*&
        (p as usize) % std::mem::align_of::<T>() == 0 &*&
        0 < std::mem::align_of::<T>() &*&
        std::mem::size_of::<T>() % std::mem::align_of::<T>() == 0;
    ens 0 <= ((p + k) as usize) &*& ((p + k) as usize) % std::mem::align_of::<T>() == 0;
{
    let a = std::mem::align_of::<T>();
    let s = std::mem::size_of::<T>();
    div_rem_nonneg(p as usize, a);
    div_rem_nonneg(s, a);
    let qp = (p as usize) / a;
    let qs = s / a;
    mul_mono_l(0, k, qs);
    mul_mono_l(0, k, s);
    mul_assoc(k, qs, a);
    mul_dist_r(qp, k * qs, a);
    mod_mul_zero(qp + k * qs, a);
}

lem array_to_u8s<T>(p: *T, n: usize)
    req [?f]array::<T>(p, n, ?vs) &*& 0 <= (p as usize) &*& (p as usize) % std::mem::align_of::<T>() == 0;
    ens [f](p as *u8)[..n * std::mem::size_of::<T>()] |-?-> ?bs &*&
        bytes_encode_elems::<T>(bs, vs) == true &*&
        length(bs) == n * std::mem::size_of::<T>();
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    std::type_size_align_multiple::<T>();
    open array::<T>(p, n, vs);
    match vs {
        nil => {
            close [f]array_::<u8>(p as *u8, 0, nil);
        }
        cons(v0, vrest) => {
            let s = std::mem::size_of::<T>();
            mul_dist_r(1, n - 1, s);
            mul_mono_l(0, n - 1, s);
            open [f]points_to::<T>(p, v0);
            to_u8s_::<T>(p);
            assert [f](p as *u8)[..s] |-?-> ?b0;
            align_ptr_add_step::<T>(p);
            array_to_u8s::<T>(p + 1, n - 1);
            assert [f]((p + 1) as *u8)[..(n - 1) * s] |-?-> ?brest;
            array__join::<u8>(p as *u8);
            take_append(s, b0, brest);
            drop_append(s, b0, brest);
        }
    }
}

lem u8s_to_array<T>(vs: list<T>, p: *T, n: usize)
    req 0 <= n &*& length(vs) == n &*& 0 <= (p as usize) &*&
        (p as usize) % std::mem::align_of::<T>() == 0 &*&
        [?f](p as *u8)[..n * std::mem::size_of::<T>()] |-?-> ?bs &*&
        bytes_encode_elems::<T>(bs, vs) == true;
    ens [f]array::<T>(p, n, vs);
{
    match vs {
        nil => {
            open [f]array_::<u8>(p as *u8, 0, bs);
            close [f]array::<T>(p, 0, nil);
        }
        cons(v0, vrest) => {
            std::alloc::is_valid_layout_size_of_align_of::<T>();
            std::type_size_align_multiple::<T>();
            let s = std::mem::size_of::<T>();
            mul_dist_r(1, n - 1, s);
            mul_mono_l(0, n - 1, s);
            array__split::<u8>(p as *u8, s);
            from_u8s_::<T>(p);
            close [f]points_to::<T>(p, v0);
            align_ptr_add_step::<T>(p);
            u8s_to_array::<T>(vrest, p + 1, n - 1);
            close [f]array::<T>(p, n, vs);
        }
    }
}

lem take_take<t>(xs: list<t>, a: i32, b: i32)
    req 0 <= a &*& a <= b;
    ens take(a, take(b, xs)) == take(a, xs);
{
    match xs {
        nil => {}
        cons(h, tl) => { if a > 0 { take_take(tl, a - 1, b - 1); } }
    }
}

lem drop_take<t>(xs: list<t>, a: i32, b: i32)
    req 0 <= a &*& a <= b;
    ens drop(a, take(b, xs)) == take(b - a, drop(a, xs));
{
    match xs {
        nil => {}
        cons(h, tl) => { if a > 0 { drop_take(tl, a - 1, b - 1); } }
    }
}

lem drop_drop<t>(xs: list<t>, a: i32, b: i32)
    req 0 <= a &*& 0 <= b;
    ens drop(b, drop(a, xs)) == drop(a + b, xs);
{
    match xs {
        nil => {}
        cons(h, tl) => { if a > 0 { drop_drop(tl, a - 1, b); } }
    }
}

lem bytes_encode_elems_take<T>(vs: list<T>, bs: list<option<u8>>, k: usize)
    req 0 <= k &*& k <= length(vs) &*& length(bs) == length(vs) * std::mem::size_of::<T>() &*&
        0 <= std::mem::size_of::<T>() &*& bytes_encode_elems::<T>(bs, vs) == true;
    ens bytes_encode_elems::<T>(take(k * std::mem::size_of::<T>(), bs), take(k, vs)) == true;
{
    match vs {
        nil => {}
        cons(v0, vrest) => {
            let s = std::mem::size_of::<T>();
            if k > 0 {
                mul_dist_r(1, k - 1, s);
                mul_mono_l(0, k - 1, s);
                mul_dist_r(1, length(vrest), s);
                mul_mono_l(0, length(vrest), s);
                mul_mono_l(k, length(vs), s);
                take_take(bs, s, k * s);
                drop_take(bs, s, k * s);
                bytes_encode_elems_take::<T>(vrest, drop(s, bs), k - 1);
            }
        }
    }
}

lem bytes_encode_elems_drop<T>(vs: list<T>, bs: list<option<u8>>, k: usize)
    req 0 <= k &*& k <= length(vs) &*& length(bs) == length(vs) * std::mem::size_of::<T>() &*&
        0 <= std::mem::size_of::<T>() &*& bytes_encode_elems::<T>(bs, vs) == true;
    ens bytes_encode_elems::<T>(drop(k * std::mem::size_of::<T>(), bs), drop(k, vs)) == true;
{
    match vs {
        nil => {}
        cons(v0, vrest) => {
            let s = std::mem::size_of::<T>();
            if k > 0 {
                mul_dist_r(1, k - 1, s);
                mul_mono_l(0, k - 1, s);
                mul_dist_r(1, length(vrest), s);
                drop_drop(bs, s, (k - 1) * s);
                bytes_encode_elems_drop::<T>(vrest, drop(s, bs), k - 1);
            }
        }
    }
}

pred copy_within_state<T>(t: thread_id_t, ptr: *T, len: usize, src_start: usize, dest: usize, count: usize, src_vs: list<T>, bs: list<option<u8>>) =
    if dest + count <= src_start {
        array::<T>(ptr, dest, ?e0) &*& foreach(e0, own::<T>(t)) &*&
        array::<T>(ptr + dest + count, src_start - (dest + count), ?e2) &*& foreach(e2, own::<T>(t)) &*&
        array::<T>(ptr + src_start + count, len - (src_start + count), ?e4) &*& foreach(e4, own::<T>(t)) &*&
        foreach(src_vs, own::<T>(t)) &*& foreach(src_vs, own::<T>(t)) &*&
        length(src_vs) == count &*& bytes_encode_elems::<T>(bs, src_vs) == true &*& length(bs) == count * std::mem::size_of::<T>()
    } else if src_start + count <= dest {
        array::<T>(ptr, src_start, ?e0) &*& foreach(e0, own::<T>(t)) &*&
        array::<T>(ptr + src_start + count, dest - (src_start + count), ?e2) &*& foreach(e2, own::<T>(t)) &*&
        array::<T>(ptr + dest + count, len - (dest + count), ?e4) &*& foreach(e4, own::<T>(t)) &*&
        foreach(src_vs, own::<T>(t)) &*& foreach(src_vs, own::<T>(t)) &*&
        length(src_vs) == count &*& bytes_encode_elems::<T>(bs, src_vs) == true &*& length(bs) == count * std::mem::size_of::<T>()
    } else if dest == src_start {
        array::<T>(ptr, src_start, ?e0) &*& foreach(e0, own::<T>(t)) &*&
        array::<T>(ptr + src_start + count, len - (src_start + count), ?e2) &*& foreach(e2, own::<T>(t)) &*&
        foreach(src_vs, own::<T>(t)) &*&
        length(src_vs) == count &*& bytes_encode_elems::<T>(bs, src_vs) == true &*& length(bs) == count * std::mem::size_of::<T>()
    } else if src_start < dest {
        array::<T>(ptr, src_start, ?e0) &*& foreach(e0, own::<T>(t)) &*&
        array::<T>(ptr + dest + count, len - (dest + count), ?e3) &*& foreach(e3, own::<T>(t)) &*&
        foreach(take(dest - src_start, src_vs), own::<T>(t)) &*&
        foreach(src_vs, own::<T>(t)) &*&
        length(src_vs) == count &*& bytes_encode_elems::<T>(bs, src_vs) == true &*& length(bs) == count * std::mem::size_of::<T>()
    } else {
        array::<T>(ptr, dest, ?e0) &*& foreach(e0, own::<T>(t)) &*&
        array::<T>(ptr + src_start + count, len - (src_start + count), ?e3) &*& foreach(e3, own::<T>(t)) &*&
        foreach(src_vs, own::<T>(t)) &*&
        foreach(drop(count - (src_start - dest), src_vs), own::<T>(t)) &*&
        length(src_vs) == count &*& bytes_encode_elems::<T>(bs, src_vs) == true &*& length(bs) == count * std::mem::size_of::<T>()
    };

lem copy_within_pre<T>(t: thread_id_t, ptr: *T, len: usize, src_start: usize, dest: usize, count: usize) -> option<isize>
    req array::<T>(ptr, len, ?elems) &*& foreach(elems, own::<T>(t)) &*&
        0 <= (ptr as usize) &*& (ptr as usize) % std::mem::align_of::<T>() == 0 &*&
        0 <= src_start &*& 0 <= count &*& src_start + count <= len &*&
        0 <= dest &*& dest + count <= len;
    ens exists::<option<isize>>(result) &*&
        copy_within_state::<T>(t, ptr, len, src_start, dest, count, ?src_vs, ?bs) &*&
        (if dest + count <= src_start || src_start + count <= dest { result == none } else { result == some(dest - src_start) }) &*&
        match result {
            none =>
                ((ptr + src_start) as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs &*&
                ((ptr + dest) as *u8)[..count * std::mem::size_of::<T>()] |-> _,
            some(offset) =>
                (ptr + dest) == (ptr + src_start) + offset &*&
                if offset == 0 {
                    ((ptr + dest) as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                } else if offset > 0 {
                    ((ptr + src_start) as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs &*&
                    (((ptr + src_start) + count) as *u8)[..offset * std::mem::size_of::<T>()] |-> _
                } else {
                    ((ptr + src_start) as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs &*&
                    ((ptr + dest) as *u8)[..-offset * std::mem::size_of::<T>()] |-> _
                }
        };
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    std::type_size_align_multiple::<T>();
    if dest + count <= src_start {
        array_split_own::<T>(t, ptr, len, dest);
        array_split_own::<T>(t, ptr + dest, len - dest, count);
        array_split_own::<T>(t, ptr + dest + count, len - dest - count, src_start - (dest + count));
        array_split_own::<T>(t, ptr + src_start, len - src_start, count);
        assert array::<T>(ptr + src_start, count, ?src_vs);
        assert array::<T>(ptr + dest, count, ?dst_vs);
        copy_foreach_dup::<T>(t, src_vs);
        copy_foreach_drop::<T>(t, dst_vs);
        align_ptr_add::<T>(ptr, src_start);
        align_ptr_add::<T>(ptr, dest);
        array_to_u8s::<T>(ptr + src_start, count);
        assert ((ptr + src_start) as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs;
        array_to_array_::<T>(ptr + dest);
        array__to_u8s_::<T>(ptr + dest, count);
        close copy_within_state::<T>(t, ptr, len, src_start, dest, count, src_vs, bs);
        close exists::<option<isize>>(none);
        return none;
    } else if src_start + count <= dest {
        array_split_own::<T>(t, ptr, len, src_start);
        array_split_own::<T>(t, ptr + src_start, len - src_start, count);
        array_split_own::<T>(t, ptr + src_start + count, len - src_start - count, dest - (src_start + count));
        array_split_own::<T>(t, ptr + dest, len - dest, count);
        assert array::<T>(ptr + src_start, count, ?src_vs);
        assert array::<T>(ptr + dest, count, ?dst_vs);
        copy_foreach_dup::<T>(t, src_vs);
        copy_foreach_drop::<T>(t, dst_vs);
        align_ptr_add::<T>(ptr, src_start);
        align_ptr_add::<T>(ptr, dest);
        array_to_u8s::<T>(ptr + src_start, count);
        assert ((ptr + src_start) as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs;
        array_to_array_::<T>(ptr + dest);
        array__to_u8s_::<T>(ptr + dest, count);
        close copy_within_state::<T>(t, ptr, len, src_start, dest, count, src_vs, bs);
        close exists::<option<isize>>(none);
        return none;
    } else if dest == src_start {
        array_split_own::<T>(t, ptr, len, src_start);
        array_split_own::<T>(t, ptr + src_start, len - src_start, count);
        assert array::<T>(ptr + src_start, count, ?src_vs);
        align_ptr_add::<T>(ptr, src_start);
        array_to_u8s::<T>(ptr + src_start, count);
        assert ((ptr + src_start) as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs;
        close copy_within_state::<T>(t, ptr, len, src_start, dest, count, src_vs, bs);
        close exists::<option<isize>>(some(0));
        return some(0);
    } else if src_start < dest {
        let off = dest - src_start;
        array_split_own::<T>(t, ptr, len, src_start);
        array_split_own::<T>(t, ptr + src_start, len - src_start, count);
        array_split_own::<T>(t, ptr + src_start + count, len - src_start - count, off);
        assert array::<T>(ptr + src_start, count, ?src_vs);
        assert array::<T>(ptr + src_start + count, off, ?over_vs);
        copy_foreach_dup::<T>(t, src_vs);
        append_take_drop_n(src_vs, off);
        foreach_unappend_own::<T>(take(off, src_vs), drop(off, src_vs), t);
        copy_foreach_drop::<T>(t, drop(off, src_vs));
        copy_foreach_drop::<T>(t, over_vs);
        align_ptr_add::<T>(ptr, src_start);
        align_ptr_add::<T>(ptr, dest);
        array_to_u8s::<T>(ptr + src_start, count);
        assert ((ptr + src_start) as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs;
        array_to_array_::<T>(ptr + src_start + count);
        array__to_u8s_::<T>(ptr + src_start + count, off);
        close copy_within_state::<T>(t, ptr, len, src_start, dest, count, src_vs, bs);
        close exists::<option<isize>>(some(off));
        return some(off);
    } else {
        let neg_off = src_start - dest;
        array_split_own::<T>(t, ptr, len, dest);
        array_split_own::<T>(t, ptr + dest, len - dest, neg_off);
        array_split_own::<T>(t, ptr + src_start, len - src_start, count);
        assert array::<T>(ptr + src_start, count, ?src_vs);
        assert array::<T>(ptr + dest, neg_off, ?over_vs);
        copy_foreach_dup::<T>(t, src_vs);
        append_take_drop_n(src_vs, count - neg_off);
        foreach_unappend_own::<T>(take(count - neg_off, src_vs), drop(count - neg_off, src_vs), t);
        copy_foreach_drop::<T>(t, take(count - neg_off, src_vs));
        copy_foreach_drop::<T>(t, over_vs);
        align_ptr_add::<T>(ptr, src_start);
        align_ptr_add::<T>(ptr, dest);
        array_to_u8s::<T>(ptr + src_start, count);
        assert ((ptr + src_start) as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs;
        array_to_array_::<T>(ptr + dest);
        array__to_u8s_::<T>(ptr + dest, neg_off);
        close copy_within_state::<T>(t, ptr, len, src_start, dest, count, src_vs, bs);
        close exists::<option<isize>>(some(-neg_off));
        return some(-neg_off);
    }
}

lem copy_within_post<T>(t: thread_id_t, ptr: *T, len: usize, src_start: usize, dest: usize, count: usize, offset_opt: option<isize>)
    req copy_within_state::<T>(t, ptr, len, src_start, dest, count, ?src_vs, ?bs) &*&
        0 <= (ptr as usize) &*& (ptr as usize) % std::mem::align_of::<T>() == 0 &*&
        0 <= src_start &*& 0 <= count &*& src_start + count <= len &*&
        0 <= dest &*& dest + count <= len &*&
        (if dest + count <= src_start || src_start + count <= dest { offset_opt == none } else { offset_opt == some(dest - src_start) }) &*&
        match offset_opt {
            none =>
                ((ptr + src_start) as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs &*&
                ((ptr + dest) as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs &*&
                (dest + count <= src_start || src_start + count <= dest),
            some(offset) =>
                offset == dest - src_start &*&
                if offset == 0 {
                    ((ptr + dest) as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                } else if offset > 0 {
                    offset < count &*&
                    ((ptr + src_start) as *u8)[..offset * std::mem::size_of::<T>()] |-?-> take(offset * std::mem::size_of::<T>(), bs) &*&
                    ((ptr + dest) as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                } else {
                    -offset < count &*&
                    (((ptr + dest) + count) as *u8)[..-offset * std::mem::size_of::<T>()] |-?-> drop((count + offset) * std::mem::size_of::<T>(), bs) &*&
                    ((ptr + dest) as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs
                }
        };
    ens array::<T>(ptr, len, ?elems2) &*& foreach(elems2, own::<T>(t));
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    std::type_size_align_multiple::<T>();
    open copy_within_state::<T>(t, ptr, len, src_start, dest, count, src_vs, bs);
    match offset_opt { none => {} some(o) => {} }
    if dest + count <= src_start {
        align_ptr_add::<T>(ptr, src_start);
        align_ptr_add::<T>(ptr, dest);
        u8s_to_array::<T>(src_vs, ptr + src_start, count);
        u8s_to_array::<T>(src_vs, ptr + dest, count);
        array_join_own::<T>(t, ptr + src_start, count, len - (src_start + count));
        array_join_own::<T>(t, ptr + dest + count, src_start - (dest + count), len - src_start);
        array_join_own::<T>(t, ptr + dest, count, len - (dest + count));
        array_join_own::<T>(t, ptr, dest, len - dest);
    } else if src_start + count <= dest {
        align_ptr_add::<T>(ptr, src_start);
        align_ptr_add::<T>(ptr, dest);
        u8s_to_array::<T>(src_vs, ptr + src_start, count);
        u8s_to_array::<T>(src_vs, ptr + dest, count);
        array_join_own::<T>(t, ptr + dest, count, len - (dest + count));
        array_join_own::<T>(t, ptr + src_start + count, dest - (src_start + count), len - dest);
        array_join_own::<T>(t, ptr + src_start, count, len - (src_start + count));
        array_join_own::<T>(t, ptr, src_start, len - src_start);
    } else if dest == src_start {
        align_ptr_add::<T>(ptr, src_start);
        u8s_to_array::<T>(src_vs, ptr + src_start, count);
        array_join_own::<T>(t, ptr + src_start, count, len - (src_start + count));
        array_join_own::<T>(t, ptr, src_start, len - src_start);
    } else if src_start < dest {
        let off = dest - src_start;
        align_ptr_add::<T>(ptr, src_start);
        align_ptr_add::<T>(ptr, dest);
        u8s_to_array::<T>(src_vs, ptr + dest, count);
        bytes_encode_elems_take::<T>(src_vs, bs, off);
        u8s_to_array::<T>(take(off, src_vs), ptr + src_start, off);
        array_join_own::<T>(t, ptr + dest, count, len - (dest + count));
        array_join_own::<T>(t, ptr + src_start, off, len - dest);
        array_join_own::<T>(t, ptr, src_start, len - src_start);
    } else {
        let neg_off = src_start - dest;
        align_ptr_add::<T>(ptr, dest);
        align_ptr_add::<T>(ptr, dest + count);
        u8s_to_array::<T>(src_vs, ptr + dest, count);
        bytes_encode_elems_drop::<T>(src_vs, bs, count - neg_off);
        u8s_to_array::<T>(drop(count - neg_off, src_vs), ptr + dest + count, neg_off);
        array_join_own::<T>(t, ptr + dest + count, neg_off, len - (src_start + count));
        array_join_own::<T>(t, ptr + dest, count, len - (dest + count));
        array_join_own::<T>(t, ptr, dest, len - dest);
    }
}


lem array_extract_elem_own<T>(t: thread_id_t, p: *T, n: usize, i: usize)
    req array::<T>(p, n, ?elems) &*& foreach(elems, own::<T>(t)) &*& 0 <= i &*& i < n;
    ens array::<T>(p, i, take(i, elems)) &*& foreach(take(i, elems), own::<T>(t)) &*&
        *(p + i) |-> nth(i, elems) &*& <T>.own(t, nth(i, elems)) &*&
        array::<T>(p + i + 1, n - i - 1, drop(i + 1, elems)) &*& foreach(drop(i + 1, elems), own::<T>(t));
{
    array_split_own::<T>(t, p, n, i);
    array_split_own::<T>(t, p + i, n - i, 1);
    assert array::<T>(p + i, 1, ?one);
    open array::<T>(p + i, 1, one);
    match one { nil => {} cons(v, tl) => {
        open array::<T>(p + i + 1, 0, tl);
        open foreach(one, own::<T>(t));
        open foreach(nil, own::<T>(t));
        open own::<T>(t)(v);
        drop_cons_nth(i, elems);
    }}
}

lem array_restore_elem_own<T>(t: thread_id_t, p: *T, n: usize, i: usize, v: T)
    req array::<T>(p, i, ?e_pre) &*& foreach(e_pre, own::<T>(t)) &*&
        *(p + i) |-> v &*& <T>.own(t, v) &*&
        array::<T>(p + i + 1, n - i - 1, ?e_suf) &*& foreach(e_suf, own::<T>(t)) &*&
        0 <= i &*& i < n;
    ens array::<T>(p, n, ?elems2) &*& foreach(elems2, own::<T>(t));
{
    close array::<T>(p + i + 1, 0, nil);
    close array::<T>(p + i, 1, cons(v, nil));
    close foreach(nil, own::<T>(t));
    close own::<T>(t)(v);
    close foreach(cons(v, nil), own::<T>(t));
    array_join_own::<T>(t, p + i, 1, n - i - 1);
    array_join_own::<T>(t, p, i, n - i);
}

lem array_extract_two_own<T>(t: thread_id_t, p: *T, n: usize, i: usize, j: usize)
    req array::<T>(p, n, ?elems) &*& foreach(elems, own::<T>(t)) &*& 0 <= i &*& i < j &*& j < n;
    ens array::<T>(p, i, ?e0) &*& foreach(e0, own::<T>(t)) &*&
        *(p + i) |-> ?vi &*& <T>.own(t, vi) &*&
        array::<T>(p + i + 1, j - i - 1, ?e1) &*& foreach(e1, own::<T>(t)) &*&
        *(p + j) |-> ?vj &*& <T>.own(t, vj) &*&
        array::<T>(p + j + 1, n - j - 1, ?e2) &*& foreach(e2, own::<T>(t));
{
    array_extract_elem_own::<T>(t, p, n, i);
    array_extract_elem_own::<T>(t, p + i + 1, n - i - 1, j - i - 1);
}

lem array_restore_two_own<T>(t: thread_id_t, p: *T, n: usize, i: usize, j: usize, vi: T, vj: T)
    req array::<T>(p, i, ?e0) &*& foreach(e0, own::<T>(t)) &*&
        *(p + i) |-> vi &*& <T>.own(t, vi) &*&
        array::<T>(p + i + 1, j - i - 1, ?e1) &*& foreach(e1, own::<T>(t)) &*&
        *(p + j) |-> vj &*& <T>.own(t, vj) &*&
        array::<T>(p + j + 1, n - j - 1, ?e2) &*& foreach(e2, own::<T>(t)) &*&
        0 <= i &*& i < j &*& j < n;
    ens array::<T>(p, n, ?elems2) &*& foreach(elems2, own::<T>(t));
{
    array_restore_elem_own::<T>(t, p + i + 1, n - i - 1, j - i - 1, vj);
    array_restore_elem_own::<T>(t, p, n, i, vi);
}


lem slice_full_borrow_eq<T>(k: lifetime_t, q: real, t: thread_id_t, s1: *[T], s2: *[T])
    req full_borrow(k, <[T]>.full_borrow_content(t, s1)) &*& [q]lifetime_token(k) &*&
        (strip_pointer_metadata(s1 as pointer) as *T) == (strip_pointer_metadata(s2 as pointer) as *T) &*&
        s1.len() == s2.len();
    ens full_borrow(k, <[T]>.full_borrow_content(t, s2)) &*& [q]lifetime_token(k);
{
    produce_lem_ptr_chunk implies(<[T]>.full_borrow_content(t, s1), <[T]>.full_borrow_content(t, s2))() {
        open slice_full_borrow_content::<T>(t, s1)();
        close slice_full_borrow_content::<T>(t, s2)();
    } {
        produce_lem_ptr_chunk implies(<[T]>.full_borrow_content(t, s2), <[T]>.full_borrow_content(t, s1))() {
            open slice_full_borrow_content::<T>(t, s2)();
            close slice_full_borrow_content::<T>(t, s1)();
        } {
            full_borrow_implies(k, <[T]>.full_borrow_content(t, s1), <[T]>.full_borrow_content(t, s2));
        }
    }
}


lem slice_full_borrow_split_empty<T>(k: lifetime_t, q: real, t: thread_id_t, s: *[T], l: *[T], r: *[T])
    nonghost_callers_only
    req full_borrow(k, <[T]>.full_borrow_content(t, s)) &*& [q]lifetime_token(k) &*&
        (strip_pointer_metadata(l as pointer) as *T) == (strip_pointer_metadata(s as pointer) as *T) &*&
        l.len() == s.len() &*&
        r.len() == 0 &*&
        pointer_within_limits(strip_pointer_metadata(r as pointer) as *T) == true;
    ens full_borrow(k, <[T]>.full_borrow_content(t, l)) &*&
        full_borrow(k, <[T]>.full_borrow_content(t, r)) &*&
        [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong(k, <[T]>.full_borrow_content(t, s), q);
    open slice_full_borrow_content::<T>(t, s)();
    let pr = strip_pointer_metadata(r as pointer) as *T;
    close slice_full_borrow_content::<T>(t, l)();
    close array::<T>(pr, 0, nil);
    close foreach(nil, own::<T>(t));
    close slice_full_borrow_content::<T>(t, r)();
    close sep(<[T]>.full_borrow_content(t, l), <[T]>.full_borrow_content(t, r))();
    {
        pred Ctx() = true;
        close Ctx();
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sep(<[T]>.full_borrow_content(t, l), <[T]>.full_borrow_content(t, r)), klong, <[T]>.full_borrow_content(t, s))() {
            open Ctx();
            open sep(<[T]>.full_borrow_content(t, l), <[T]>.full_borrow_content(t, r))();
            open slice_full_borrow_content::<T>(t, l)();
            open slice_full_borrow_content::<T>(t, r)();
            open array::<T>(pr, 0, ?er);
            open foreach(er, own::<T>(t));
            close slice_full_borrow_content::<T>(t, s)();
        } {
            close_full_borrow_strong(klong, <[T]>.full_borrow_content(t, s), sep(<[T]>.full_borrow_content(t, l), <[T]>.full_borrow_content(t, r)));
            full_borrow_mono(klong, k, sep(<[T]>.full_borrow_content(t, l), <[T]>.full_borrow_content(t, r)));
            full_borrow_split(k, <[T]>.full_borrow_content(t, l), <[T]>.full_borrow_content(t, r));
        }
    }
}


lem array_share_get_elem<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, i: usize)
    req [_]array_share::<T>(k, t, p, n) &*& 0 <= i &*& i < n;
    ens [_](<T>.share(k, t, p + i));
{
    open array_share::<T>(k, t, p, n);
    if i != 0 {
        array_share_get_elem::<T>(k, t, p + 1, n - 1, i - 1);
    }
}


lem drop_append_l<t>(xs: list<t>, ys: list<t>, n: i32)
    req 0 <= n &*& n <= length(xs);
    ens drop(n, append(xs, ys)) == append(drop(n, xs), ys);
{
    match xs {
        nil => {}
        cons(h, tl) => {
            if n > 0 {
                drop_append_l(tl, ys, n - 1);
            }
        }
    }
}

lem foreach_rotate_own<T>(t: thread_id_t, elems: list<T>, k: usize)
    req foreach(elems, own::<T>(t)) &*& 0 <= k &*& k <= length(elems);
    ens foreach(append(drop(k, elems), take(k, elems)), own::<T>(t));
{
    append_take_drop_n(elems, k);
    foreach_unappend_own::<T>(take(k, elems), drop(k, elems), t);
    foreach_append_own::<T>(drop(k, elems), take(k, elems), t);
}

fix bytes_encode_mu<U>(bs: list<option<u8>>, ws: list<std::mem::MaybeUninit<U>>) -> bool {
    match ws {
        nil => bs == nil,
        cons(w, ws0) =>
            length(bs) >= std::mem::size_of::<U>() &&
            w == std::MaybeUninit_of_u8s::<U>(take(std::mem::size_of::<U>(), bs)) &&
            bytes_encode_mu::<U>(drop(std::mem::size_of::<U>(), bs), ws0)
    }
}

lem take_drop_commute<t>(xs: list<t>, a: i32, b: i32)
    req 0 <= a &*& 0 <= b &*& a + b <= length(xs);
    ens take(b, drop(a, xs)) == drop(a, take(a + b, xs));
{
    match xs {
        nil => {}
        cons(h, tl) => {
            if a > 0 {
                take_drop_commute(tl, a - 1, b);
            }
        }
    }
}

lem u8s_to_array_mu<U>(p: *std::mem::MaybeUninit<U>, n: usize)
    req (p as *u8)[..n * std::mem::size_of::<U>()] |-?-> ?bs &*&
        0 <= n &*& 0 < std::mem::size_of::<U>() &*&
        0 <= (p as usize) &*& (p as usize) % std::mem::align_of::<U>() == 0;
    ens array::<std::mem::MaybeUninit<U>>(p, n, ?ws) &*&
        bytes_encode_mu::<U>(bs, ws) == true;
{
    std::alloc::is_valid_layout_size_of_align_of::<U>();
    std::type_size_align_multiple::<U>();
    let sz = std::mem::size_of::<U>();
    let i = n;
    close array::<std::mem::MaybeUninit<U>>(p + n, 0, nil);
    while i > 0
        inv 0 <= i &*& i <= n &*&
            (p as *u8)[..i * sz] |-?-> take(i * sz, bs) &*&
            array::<std::mem::MaybeUninit<U>>(p + i, n - i, ?ws_suf) &*&
            bytes_encode_mu::<U>(drop(i * sz, bs), ws_suf) == true;
        decreases i;
    {
        mul_dist_r(i - 1, 1, sz);
        mul_mono_l(0, i - 1, sz);
        mul_mono_l(i, n, sz);
        array__split::<u8>(p as *u8, (i - 1) * sz);
        take_take(bs, (i - 1) * sz, i * sz);
        drop_take(bs, (i - 1) * sz, i * sz);
        align_ptr_add::<std::mem::MaybeUninit<U>>(p, i - 1);
        assert ((p + (i - 1)) as *u8)[..sz] |-?-> ?bs_elem;
        std::u8s_to_MaybeUninit::<U>(p + (i - 1));
        close array::<std::mem::MaybeUninit<U>>(p + (i - 1), n - (i - 1), cons(std::MaybeUninit_of_u8s::<U>(bs_elem), ws_suf));
        take_drop_commute(bs, (i - 1) * sz, sz);
        drop_drop(bs, (i - 1) * sz, sz);
        i = i - 1;
    }
    open array_::<u8>(p as *u8, 0, _);
}

lem array_mu_to_u8s<U>(ws: list<std::mem::MaybeUninit<U>>, p: *std::mem::MaybeUninit<U>, bs: list<option<u8>>)
    req array::<std::mem::MaybeUninit<U>>(p, length(ws), ws) &*&
        bytes_encode_mu::<U>(bs, ws) == true &*&
        0 < std::mem::size_of::<U>() &*&
        0 <= (p as usize) &*& (p as usize) % std::mem::align_of::<U>() == 0;
    ens (p as *u8)[..length(ws) * std::mem::size_of::<U>()] |-?-> bs;
{
    match ws {
        nil => {
            open array::<std::mem::MaybeUninit<U>>(p, 0, nil);
            close array_::<u8>(p as *u8, 0, nil);
        }
        cons(w, ws0) => {
            std::alloc::is_valid_layout_size_of_align_of::<U>();
            std::type_size_align_multiple::<U>();
            let sz = std::mem::size_of::<U>();
            mul_dist_r(1, length(ws0), sz);
            mul_mono_l(0, length(ws0), sz);
            open array::<std::mem::MaybeUninit<U>>(p, length(ws), ws);
            let bs0 = take(sz, bs);
            let bs_rest = drop(sz, bs);
            std::MaybeUninit_to_u8s::<U>(p, bs0);
            align_ptr_add_step::<std::mem::MaybeUninit<U>>(p);
            array_mu_to_u8s::<U>(ws0, p + 1, bs_rest);
            array__join::<u8>(p as *u8);
            append_take_drop_n(bs, sz);
        }
    }
}

lem rotate_swap_step_ge<T>(e_pref: list<T>, a: list<T>, b: list<T>, c: list<T>, e_suf: list<T>, target: list<T>)
    req length(b) == length(c) &*&
        append(e_pref, append(append(drop(length(a) + length(b), append(append(a, b), c)), take(length(a) + length(b), append(append(a, b), c))), e_suf)) == target;
    ens append(e_pref, append(append(drop(length(a), append(a, c)), take(length(a), append(a, c))), append(b, e_suf))) == target;
{
    drop_append(length(a) + length(b), append(a, b), c);
    take_append_l(length(a) + length(b), append(a, b), c);
    drop_append(length(a), a, c);
    take_append_l(length(a), a, c);
    append_assoc(c, a, b);
    append_assoc(append(c, a), b, e_suf);
}

lem rotate_swap_step_lt<T>(e_pref: list<T>, a: list<T>, b: list<T>, c: list<T>, e_suf: list<T>, target: list<T>)
    req length(a) == length(b) &*&
        append(e_pref, append(append(drop(length(a), append(a, append(b, c))), take(length(a), append(a, append(b, c)))), e_suf)) == target;
    ens append(append(e_pref, b), append(append(drop(length(a), append(a, c)), take(length(a), append(a, c))), e_suf)) == target;
{
    drop_append(length(a), a, append(b, c));
    take_append_l(length(a), a, append(b, c));
    drop_append(length(a), a, c);
    take_append_l(length(a), a, c);
    append_assoc(b, c, a);
    append_assoc(b, append(c, a), e_suf);
    append_assoc(e_pref, b, append(append(c, a), e_suf));
}

lem rotate_edge_zero<T>(e_mid: list<T>, left: usize)
    req 0 <= left &*& left <= length(e_mid) &*& (left == 0 || left == length(e_mid));
    ens append(drop(left, e_mid), take(left, e_mid)) == e_mid;
{
    if left == 0 {
        append_nil(e_mid);
    } else {
        drop_length(e_mid);
        take_length(e_mid);
    }
}

lem mod_trans(x: usize, a: usize, b: usize)
    req 0 <= x &*& 0 < a &*& 0 < b &*& x % a == 0 &*& a % b == 0;
    ens x % b == 0;
{
    div_rem_nonneg(x, a);
    div_rem_nonneg(a, b);
    let q1 = x / a;
    let q2 = a / b;
    mul_assoc(q1, q2, b);
    div_rem_nonneg(x, b);
    let r = x % b;
    let q = x / b;
    // x == (q1 * q2) * b and x == q * b + r with 0 <= r < b => r == 0
    if r > 0 {
        if q >= q1 * q2 {
            mul_mono_l(q1 * q2, q, b);
        } else {
            mul_mono_l(q + 1, q1 * q2, b);
        }
    }
}

@*/
