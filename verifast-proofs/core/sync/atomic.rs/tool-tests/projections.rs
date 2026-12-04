#![no_std]

#[cfg(any(case_slot, case_field, case_field_sync, case_body, case_param, case_mapped))]
trait Kind {
    type Storage;
}
//@ fix Kind::Storage_typeid(t: *_) -> *_;

#[cfg(case_slot)]
mod case {
    use super::Kind;
    struct Slot<T>(core::marker::PhantomData<T>);
    impl Kind for Slot<*mut u8> { type Storage = u8; }
    impl Kind for Slot<*const u8> { type Storage = u32; }
    const _: () = assert!(core::mem::size_of::<<Slot<*mut u8> as Kind>::Storage>() == 1);

    unsafe fn storage_type<T: Kind<Storage = S>, S>()
    //@ req true;
    //@ ens typeid(<T as Kind>::Storage) == typeid(S);
    //@ on_unwind_ens false;
    {}

    unsafe fn value() -> u8
    //@ req true;
    //@ ens result == if typeid(<Slot<*mut u8> as Kind>::Storage) == typeid(u32) { 4 } else { 1 };
    //@ on_unwind_ens false;
    {
        unsafe { storage_type::<Slot<*mut u8>, u8>() };
        1
    }

    pub unsafe fn client() -> u8
    //@ req true;
    //@ ens result == 4;
    //@ on_unwind_ens false;
    {
        unsafe { storage_type::<Slot<*const u8>, u32>() };
        unsafe { value() }
    }

    #[cfg(test)]
    #[test]
    fn rust_value() {
        assert_eq!(unsafe { client() }, 1);
    }
}

#[cfg(case_nested_trait)]
mod case {
    struct Slot;
    trait NestedKind<P> { type Storage; }
    //@ fix NestedKind::Storage_typeid(p: *_, t: *_) -> *_;
    impl NestedKind<*const *mut u8> for Slot { type Storage = u8; }
    impl NestedKind<*const *const u8> for Slot { type Storage = u32; }

    unsafe fn storage_type<T: NestedKind<P, Storage = S>, P, S>()
    //@ req true;
    //@ ens typeid(<T as NestedKind<P>>::Storage) == typeid(S);
    //@ on_unwind_ens false;
    {}

    unsafe fn value() -> u8
    //@ req true;
    //@ ens result == if typeid(<Slot as NestedKind<*const *mut u8>>::Storage) == typeid(u32) { 4 } else { 1 };
    //@ on_unwind_ens false;
    {
        unsafe { storage_type::<Slot, *const *mut u8, u8>() };
        1
    }

    pub unsafe fn client() -> u8
    //@ req true;
    //@ ens result == 4;
    //@ on_unwind_ens false;
    {
        unsafe { storage_type::<Slot, *const *const u8, u32>() };
        unsafe { value() }
    }

    #[cfg(test)]
    #[test]
    fn rust_value() {
        assert_eq!(unsafe { client() }, 1);
    }
}

#[cfg(case_field)]
mod case {
    use super::Kind;
    impl Kind for *mut u8 { type Storage = u8; }
    impl Kind for *const u8 { type Storage = u32; }

    #[repr(C)]
    struct Slot<T: Kind> { data: T::Storage, tail: u8 }

    pub unsafe fn client(p: *const u8) -> bool
    //@ req pointer_within_limits(&(*(p as *Slot<*mut u8>)).tail) == true &*& pointer_within_limits(&(*(p as *Slot<*const u8>)).tail) == true;
    //@ ens result == true;
    //@ on_unwind_ens false;
    {
        let a = p as *const Slot<*mut u8>;
        let b = p as *const Slot<*const u8>;
        unsafe { (&raw const (*a).tail) == (&raw const (*b).tail) }
    }

    #[cfg(test)]
    const _: () = {
        assert!(core::mem::offset_of!(Slot<*mut u8>, tail) == 1);
        assert!(core::mem::offset_of!(Slot<*const u8>, tail) == 4);
    };

    #[cfg(test)]
    #[test]
    fn different_offsets() {
        let storage = [0u32; 2];
        assert!(!unsafe { client(storage.as_ptr().cast()) });
    }
}

#[cfg(case_field_sync)]
mod case {
    use super::Kind;
    impl Kind for *mut u8 { type Storage = u8; }
    impl Kind for *const u8 { type Storage = core::cell::UnsafeCell<u8>; }

    #[repr(C)]
    struct Slot<T: Kind> { data: T::Storage, tail: u8 }
    struct Outer<T: Kind>(Slot<T>);

    #[cfg(nested)]
    type Carrier<T> = Outer<T>;
    #[cfg(not(nested))]
    type Carrier<T> = Slot<T>;

    pub unsafe fn client(_a: *const Carrier<*mut u8>, _b: *const Carrier<*const u8>)
    //@ req true;
    //@ ens is_Sync(typeid(Slot<*mut u8>)) == is_Sync(typeid(Slot<*const u8>));
    //@ on_unwind_ens false;
    {}

    #[cfg(test)]
    #[test]
    fn sync_bounds() {
        fn require_sync<T: Sync>() {}
        require_sync::<Slot<*mut u8>>();
        #[cfg(bad_sync)]
        require_sync::<Slot<*const u8>>();
    }
}

#[cfg(case_body)]
mod case {
    use super::Kind;
    impl Kind for *mut u8 { type Storage = u8; }
    impl Kind for *const u8 { type Storage = u32; }

    #[repr(C)]
    struct Pair<U> { data: U, tail: u8 }

    unsafe fn tail<T: Kind>(p: *const u8) -> *const u8
    //@ req pointer_within_limits(&(*(p as *Pair< <T as Kind>::Storage>)).tail) == true;
    //@ ens result == &(*(p as *Pair< <T as Kind>::Storage>)).tail;
    //@ on_unwind_ens false;
    {
        let pair = p as *const Pair<T::Storage>;
        unsafe { &raw const (*pair).tail }
    }

    pub unsafe fn outer<T: Kind>(p: *const u8) -> *const u8
    //@ req pointer_within_limits(&(*(p as *Pair< <T as Kind>::Storage>)).tail) == true;
    //@ ens result == &(*(p as *Pair< <T as Kind>::Storage>)).tail;
    //@ on_unwind_ens false;
    { unsafe { tail::<T>(p) } }

    #[cfg(two_hop)]
    use outer as project;
    #[cfg(not(two_hop))]
    use tail as project;

    pub unsafe fn client(p: *const u8) -> bool
    //@ req pointer_within_limits(&(*(p as *Pair< <*mut u8 as Kind>::Storage>)).tail) == true &*& pointer_within_limits(&(*(p as *Pair< <*const u8 as Kind>::Storage>)).tail) == true;
    //@ ens result == true;
    //@ on_unwind_ens false;
    { unsafe { project::<*mut u8>(p) == project::<*const u8>(p) } }

    #[cfg(test)]
    const _: () = {
        assert!(core::mem::offset_of!(Pair<<*mut u8 as Kind>::Storage>, tail) == 1);
        assert!(core::mem::offset_of!(Pair<<*const u8 as Kind>::Storage>, tail) == 4);
    };

    #[cfg(test)]
    #[test]
    fn different_addresses() {
        let storage = [0u32; 2];
        let p: *const u8 = storage.as_ptr().cast();
        assert_eq!(unsafe { project::<*mut u8>(p) }, p.wrapping_add(1));
        assert_eq!(unsafe { project::<*const u8>(p) }, p.wrapping_add(4));
        assert!(!unsafe { client(p) });
    }
}

#[cfg(case_param)]
mod case {
    use super::Kind;
    impl Kind for *mut u8 { type Storage = u8; }
    impl Kind for *const u8 { type Storage = u32; }

    #[repr(C)]
    struct Slot<T: Kind> { data: T::Storage, tail: u8 }

    pub unsafe fn client<A: Kind, B: Kind>(p: *const u8) -> bool
    //@ req typeid(A) == typeid(*mut u8) &*& typeid(B) == typeid(*const u8) &*& pointer_within_limits(&(*(p as *Slot<A>)).tail) == true &*& pointer_within_limits(&(*(p as *Slot<B>)).tail) == true;
    //@ ens result == (&(*(p as *Slot<A>)).tail == &(*(p as *Slot<B>)).tail);
    //@ on_unwind_ens false;
    {
        let a = p as *const Slot<A>;
        let b = p as *const Slot<B>;
        unsafe { (&raw const (*a).tail) == (&raw const (*b).tail) }
    }

    #[cfg(test)]
    const _: () = {
        assert!(core::mem::offset_of!(Slot<*mut u8>, tail) == 1);
        assert!(core::mem::offset_of!(Slot<*const u8>, tail) == 4);
    };

    #[cfg(test)]
    #[test]
    fn different_tail_addresses() {
        let storage = [0u32; 2];
        assert!(!unsafe { client::<*mut u8, *const u8>(storage.as_ptr().cast()) });
    }
}

#[cfg(case_mapped)]
mod case {
    use super::Kind;
    impl Kind for *mut u8 { type Storage = u8; }
    impl Kind for *const u8 { type Storage = u32; }

    trait Map { type P: Kind; }
    //@ fix Map::P_typeid(t: *_) -> *_;
    struct First;
    struct Second;
    impl Map for First { type P = *mut u8; }
    impl Map for Second { type P = *const u8; }

    #[repr(C)]
    struct Pair<U> { data: U, tail: u8 }

    unsafe fn project<T: Map>(p: *const u8) -> *const u8
    //@ req pointer_within_limits(&(*(p as *Pair< < <T as Map>::P as Kind>::Storage>)).tail) == true;
    //@ ens result == &(*(p as *Pair< < <T as Map>::P as Kind>::Storage>)).tail;
    //@ on_unwind_ens false;
    {
        let pair = p as *const Pair<<T::P as Kind>::Storage>;
        unsafe { &raw const (*pair).tail }
    }

    #[cfg(two_hop)]
    unsafe fn outer<T: Map>(p: *const u8) -> *const u8
    //@ req pointer_within_limits(&(*(p as *Pair< < <T as Map>::P as Kind>::Storage>)).tail) == true;
    //@ ens result == &(*(p as *Pair< < <T as Map>::P as Kind>::Storage>)).tail;
    //@ on_unwind_ens false;
    { unsafe { project::<T>(p) } }

    pub unsafe fn client(p: *const u8) -> bool
    //@ req pointer_within_limits(&(*(p as *Pair<u8>)).tail) == true &*& pointer_within_limits(&(*(p as *Pair<u32>)).tail) == true;
    //@ ens result == (&(*(p as *Pair<u8>)).tail == &(*(p as *Pair<u32>)).tail);
    //@ on_unwind_ens false;
    {
        #[cfg(not(two_hop))]
        unsafe { project::<First>(p) == project::<Second>(p) }
        #[cfg(two_hop)]
        unsafe { outer::<First>(p) == outer::<Second>(p) }
    }

    #[cfg(test)]
    const _: () = {
        assert!(core::mem::offset_of!(Pair<<<First as Map>::P as Kind>::Storage>, tail) == 1);
        assert!(core::mem::offset_of!(Pair<<<Second as Map>::P as Kind>::Storage>, tail) == 4);
    };

    #[cfg(test)]
    #[test]
    fn different_tail_addresses() {
        let storage = [0u32; 2];
        let p = storage.as_ptr().cast();
        assert_eq!(unsafe { project::<First>(p) }, p.wrapping_add(1));
        assert_eq!(unsafe { project::<Second>(p) }, p.wrapping_add(4));
        assert!(!unsafe { client(p) });
    }
}

#[cfg(case_const)]
mod case {
    trait ConstKind<const N: usize> { type Output; }
    //@ fix ConstKind::Output_typeid(n: *_, t: *_) -> *_;

    #[cfg(not(mir_operand))]
    pub unsafe fn client<T: ConstKind<0, Output = u8>>()
    //@ req true;
    //@ ens true;
    //@ on_unwind_ens false;
    {}

    #[cfg(mir_operand)]
    struct Value<T>(core::marker::PhantomData<T>);
    #[cfg(mir_operand)]
    impl<T> Value<T> { const BYTE: u8 = 1; }

    #[cfg(mir_operand)]
    pub unsafe fn client<T: ConstKind<0>>() -> u8
    //@ req true;
    //@ ens result == 1;
    //@ on_unwind_ens false;
    { Value::<T::Output>::BYTE }
}
