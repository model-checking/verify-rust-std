// A stand-in for the parts of library/alloc/src/vec/mod.rs that into_iter.rs uses. `into_iter` is the library's.

use core::marker::PhantomData;
use core::mem::{ManuallyDrop, SizedTypeProperties};
use core::ptr;

use crate::alloc::{Allocator, Global};
use crate::raw_vec::RawVec;

mod into_iter;

#[stable(feature = "rust1", since = "1.0.0")]
pub use self::into_iter::IntoIter;

#[stable(feature = "rust1", since = "1.0.0")]
pub struct Vec<T, A: Allocator = Global> {
    buf: RawVec<T, A>,
    len: usize,
}

impl<T, A: Allocator> Vec<T, A> {
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn new_in(alloc: A) -> Self {
        Vec { buf: RawVec::new_in(alloc), len: 0 }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn allocator(&self) -> &A {
        self.buf.allocator()
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn len(&self) -> usize {
        self.len
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> IntoIterator for Vec<T, A> {
    type Item = T;
    type IntoIter = IntoIter<T, A>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        let me = ManuallyDrop::new(self);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let alloc = ManuallyDrop::new(ptr::read(me.allocator()));
            let buf = me.buf.non_null();
            let begin = buf.as_ptr();
            let end = if T::IS_ZST {
                begin.wrapping_byte_add(me.len())
            } else {
                begin.add(me.len()) as *const T
            };
            let cap = me.buf.capacity();
            IntoIter { buf, phantom: PhantomData, cap, alloc, ptr: buf, end }
        }
    }
}
