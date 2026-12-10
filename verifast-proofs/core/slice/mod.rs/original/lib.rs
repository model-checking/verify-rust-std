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

                if ::core::ub_checks::$kind() {
                    precondition_check($($arg,)*);
                }
            }
        };
    }
    #[unstable(feature = "ub_checks", issue = "none")]
    pub use assert_unsafe_precondition;
}

pub mod slice;
