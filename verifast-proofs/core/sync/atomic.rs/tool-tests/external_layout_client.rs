#![no_std]
#![cfg_attr(
    any(inherent, opaque, width, associated, fixed),
    feature(generic_const_exprs)
)]
#![allow(incomplete_features)]

#[cfg(any(ext_field, ext_bound, ext_inherited, ext_erased))]
mod foreign {
    #[cfg(ext_field)]
    use layout_provider::Field as Carrier;
    #[cfg(ext_bound)]
    use layout_provider::Bound as Carrier;
    #[cfg(ext_inherited)]
    use layout_provider::Inherited as Carrier;
    #[cfg(ext_erased)]
    use layout_provider::Erased as Carrier;

    pub unsafe fn client(_: *const Carrier<layout_provider::Marker>)
    //@ req true;
    //@ ens true;
    //@ on_unwind_ens false;
    {}
}

#[cfg(any(inherent, opaque, width, associated, direct, fixed))]
mod layout_case {
    #[cfg(inherent)]
    use layout_provider::Inherent as Field;
    #[cfg(opaque)]
    use layout_provider::Opaque as Field;
    #[cfg(width)]
    use layout_provider::Width as Field;
    #[cfg(any(associated, direct))]
    use layout_provider::Associated as Field;
    #[cfg(fixed)]
    use layout_provider::Fixed as Field;

    #[repr(C)]
    pub struct Slot<F> { data: F, tail: u8 }

    pub unsafe fn client(a: *const Slot<Field<*mut u8>>, b: *const Slot<Field<*const u8>>) -> bool
    //@ req a == b &*& pointer_within_limits(&(*a).tail) == true &*& pointer_within_limits(&(*b).tail) == true;
    //@ ens result == true;
    //@ on_unwind_ens false;
    {
        unsafe { (&raw const (*a).tail) == (&raw const (*b).tail) }
    }

    #[cfg(test)]
    const _: () = {
        assert!(core::mem::offset_of!(Slot<Field<*mut u8>>, tail) == 1);
        assert!(core::mem::offset_of!(Slot<Field<*const u8>>, tail) == if cfg!(fixed) { 1 } else { 4 });
    };

    #[cfg(test)]
    #[test]
    fn compare_tails() {
        let storage = [0u32; 2];
        let base = storage.as_ptr();
        assert_eq!(unsafe { client(base.cast(), base.cast()) }, cfg!(fixed));
        #[cfg(opaque)]
        {
            fn tail<F>(_: F) -> usize { core::mem::offset_of!(Slot<F>, tail) }
            assert_eq!(tail(layout_provider::opaque_value::<*mut u8>()), 1);
            assert_eq!(tail(layout_provider::opaque_value::<*const u8>()), 4);
        }
    }
}
