#![no_std]
use core::{num::NonZeroUsize, ptr::NonNull};

// This pointer is constructed solely from an integer with no provenance.
const _: () = {
    let bits = unsafe { core::mem::transmute::<usize, NonZeroUsize>(usize::MAX) };
    assert!(bits.get() == NonZeroUsize::MAX.get());
    let ptr = NonNull::<u8>::without_provenance(bits);
    assert!(unsafe { core::mem::transmute::<NonNull<u8>, usize>(ptr) } == usize::MAX);
};
