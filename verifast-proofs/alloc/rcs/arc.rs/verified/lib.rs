// verifast_options{skip_specless_fns ignore_unwind_paths}

#![allow(dead_code)]
#![allow(unused_features)]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![no_std]
#![stable(feature = "rust1", since = "1.0.0")]

#![feature(allocator_api)]
#![feature(allocator_ext)]
#![feature(allow_internal_unstable)]
#![feature(box_into_inner)]
#![feature(cast_maybe_uninit)]
#![feature(cell_get_cloned)]
#![feature(cfg_sanitize)]
#![feature(clone_to_uninit)]
#![feature(coerce_unsized)]
#![feature(const_clone)]
#![feature(const_cmp)]
#![feature(const_convert)]
#![feature(const_default)]
#![feature(const_destruct)]
#![feature(const_drop_in_place)]
#![feature(const_eval_select)]
#![feature(const_heap)]
#![feature(const_option_ops)]
#![feature(const_trait_impl)]
#![feature(const_try)]
#![feature(core_intrinsics)]
#![feature(deref_pure_trait)]
#![feature(diagnostic_on_move)]
#![feature(dispatch_from_dyn)]
#![feature(dropck_eyepatch)]
#![feature(ergonomic_clones)]
#![feature(error_generic_member_access)]
#![feature(exact_size_is_empty)]
#![feature(extend_one)]
#![feature(generic_atomic)]
#![feature(hasher_prefixfree_extras)]
#![feature(intrinsics)]
#![feature(legacy_receiver_trait)]
#![feature(likely_unlikely)]
#![feature(maybe_uninit_array_assume_init)]
#![feature(maybe_uninit_fill)]
#![feature(min_specialization)]
#![feature(panic_internals)]
#![feature(pin_coerce_unsized_trait)]
#![feature(ptr_alignment_type)]
#![feature(ptr_cast_array)]
#![feature(ptr_cast_slice)]
#![feature(ptr_internals)]
#![feature(ptr_metadata)]
#![feature(register_tool)]
#![feature(rustc_attrs)]
#![feature(rustdoc_internals)]
#![feature(set_ptr_value)]
#![feature(share_trait)]
#![feature(sized_type_properties)]
#![feature(slice_from_ptr_range)]
#![feature(slice_internals)]
#![feature(slice_ptr_get)]
#![feature(specialization)]
#![feature(staged_api)]
#![feature(std_internals)]
#![feature(temporary_niche_types)]
#![feature(trivial_clone)]
#![feature(trusted_len)]
#![feature(try_blocks)]
#![feature(try_trait_v2)]
#![feature(try_trait_v2_residual)]
#![feature(ub_checks)]
#![feature(unsize)]
#![feature(unsized_fn_params)]
#![register_tool(lint)]

extern crate alloc as std;

#[stable(feature = "rust1", since = "1.0.0")]
pub use std::alloc as alloc;
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::borrow as borrow;
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::boxed as boxed;
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::collections as collections;
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::string as string;
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::vec as vec;

mod rc {
    fn ptr_cast_unit__VeriFast_wrapper<T: ?Sized>(ptr: *const T) -> *const ()
    //@ req true;
    //@ ens (result as usize) == (ptr as usize);
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        ptr.cast::<()>()
    }

    fn ptr_addr__VeriFast_wrapper(ptr: *const ()) -> usize
    //@ req true;
    //@ ens result == (ptr as usize);
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        ptr.addr()
    }

    pub(crate) fn is_dangling<T: ?Sized>(ptr: *const T) -> bool
    //@ req true;
    //@ ens result == ((ptr as usize) == usize::MAX);
    //@ on_unwind_ens false;
    {
        ptr_addr__VeriFast_wrapper(ptr_cast_unit__VeriFast_wrapper(ptr)) == usize::MAX
    }
    #[rustc_specialization_trait]
    pub(crate) trait MarkerEq: Eq {}
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod arc;

extern crate arc_atomic_cas;
extern crate arc_pin;
