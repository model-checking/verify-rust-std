use core::ptr;

use super::{IsZero, Vec};
use crate::alloc::Allocator;
use crate::raw_vec::RawVec;

// Specialization trait used for Vec::from_elem
pub(super) trait SpecFromElem: Sized {
    fn from_elem<A: Allocator>(elem: Self, n: usize, alloc: A) -> Vec<Self, A>;
}

impl<T: Clone> SpecFromElem for T {
    default fn from_elem<A: Allocator>(elem: Self, n: usize, alloc: A) -> Vec<Self, A> {
        let mut v = Vec::with_capacity_in(n, alloc);
        v.extend_with(n, elem);
        v
    }
}

impl<T: Clone + IsZero> SpecFromElem for T {
    #[inline]
    default fn from_elem<A: Allocator>(elem: T, n: usize, alloc: A) -> Vec<T, A> {
        if elem.is_zero() {
            return Vec { buf: RawVec::with_capacity_zeroed_in(n, alloc), len: n };
        }
        let mut v = Vec::with_capacity_in(n, alloc);
        v.extend_with(n, elem);
        v
    }
}

impl SpecFromElem for i8 {
    #[inline]
    fn from_elem<A: Allocator>(elem: i8, n: usize, alloc: A) -> Vec<i8, A> {
        if elem == 0 {
            return Vec { buf: RawVec::with_capacity_zeroed_in(n, alloc), len: n };
        }
        let mut v = Vec::with_capacity_in(n, alloc);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            ptr::write_bytes(v.as_mut_ptr(), elem as u8, n);
            v.set_len(n);
        }
        v
    }
}

impl SpecFromElem for u8 {
    #[inline]
    fn from_elem<A: Allocator>(elem: u8, n: usize, alloc: A) -> Vec<u8, A> {
        if elem == 0 {
            return Vec { buf: RawVec::with_capacity_zeroed_in(n, alloc), len: n };
        }
        let mut v = Vec::with_capacity_in(n, alloc);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            ptr::write_bytes(v.as_mut_ptr(), elem, n);
            v.set_len(n);
        }
        v
    }
}

// A better way would be to implement this for all ZSTs which are `Copy` and have trivial `Clone`
// but the latter cannot be detected currently
impl SpecFromElem for () {
    #[inline]
    fn from_elem<A: Allocator>(_elem: (), n: usize, alloc: A) -> Vec<(), A> {
        let mut v = Vec::with_capacity_in(n, alloc);
        // SAFETY: the capacity has just been set to `n`
        // and `()` is a ZST with trivial `Clone` implementation
        unsafe {
            v.set_len(n);
        }
        v
    }
}

#[cfg(kani)]
mod verify {
    use core::kani;

    use super::*;
    use crate::alloc::Global;
    use crate::vec::into_iter::verify::{AllocState, MODEL_BYTES, OverAlloc};

    macro_rules! byte_repeat {
        ($check:ident, $ty:ty $(, $negative:expr)?) => {
            fn $check<A: Allocator>(alloc: A) -> bool {
                let elem: $ty = kani::any();
                let n: usize = kani::any();
                kani::assume(n < MODEL_BYTES);
                // Witnesses describe the inputs to the specialization before
                // it creates the symbolic heap object.
                if n <= 16 {
                    kani::cover(n != 0 && elem == 0, "zeroed allocator path");
                    kani::cover(n != 0 && elem != 0, "nonzero byte fill");
                    kani::cover(n == 0, "empty vector needs no allocation");
                    $(kani::cover(n != 0 && elem == $negative, "negative byte fill");)?
                }

                let vec = <$ty as SpecFromElem>::from_elem(elem, n, alloc);
                assert!(vec.len() == n && vec.capacity() == n);
                if n != 0 {
                    let i = kani::any_where(|i: &usize| *i < n);
                    assert!(vec[i] == elem);
                }
                drop(vec);
                n != 0
            }
        };
    }

    byte_repeat!(signed, i8, i8::MIN);
    byte_repeat!(unsigned, u8);

    fn unit<A: Allocator>(alloc: A) {
        let n: usize = kani::any();
        let vec = <() as SpecFromElem>::from_elem((), n, alloc);
        assert!(vec.len() == n && vec.capacity() == usize::MAX);
        kani::cover(n == usize::MAX, "ZST uses the full usize range");
        kani::cover(n == 0, "empty ZST vector");
        drop(vec);
    }

    macro_rules! repeat {
        ($check:ident; $global:ident, $overalloc:ident, $tracked:ident) => {
            #[kani::proof]
            fn $global() {
                $check(Global);
            }

            #[kani::proof]
            fn $overalloc() {
                $check(OverAlloc);
            }

            #[kani::proof]
            fn $tracked() {
                let state = AllocState::default();
                let allocated = $check(state.allocator());
                state.check(allocated);
            }
        };
    }

    repeat!(signed; check_from_elem_i8, check_from_elem_i8_overalloc, check_from_elem_i8_drop_alloc);
    repeat!(unsigned; check_from_elem_u8, check_from_elem_u8_overalloc, check_from_elem_u8_drop_alloc);

    #[kani::proof]
    fn check_from_elem_unit() {
        unit(Global);
    }

    #[kani::proof]
    fn check_from_elem_unit_overalloc() {
        unit(OverAlloc);
    }

    #[kani::proof]
    fn check_from_elem_unit_drop_alloc() {
        let state = AllocState::default();
        unit(state.allocator());
        state.check(false);
    }
}
