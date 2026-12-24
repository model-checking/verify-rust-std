//! Symbolic heap slices for the project runner. With 12 object bits,
//! the signed offset of a one-past pointer has 51 magnitude bits.
use crate::kani;
use crate::mem::MaybeUninit;

pub(super) const MAX: usize = (1usize << (usize::BITS - 13)) - 1;

unsafe extern "C" {
    fn malloc(size: usize) -> *mut u8;
    fn free(p: *mut u8);
}

// One allocation per proof. The higher-ranked callback cannot return
// any reference to it. Keep a real pointer even for an empty slice.
pub(super) fn with_buffer(f: impl FnOnce(&mut [MaybeUninit<u8>])) {
    let n: usize = kani::any();
    kani::assume(n <= MAX);
    // SAFETY: C allocation, alignment one. Size is nonzero and <= isize::MAX.
    let p = unsafe { malloc(n.max(1)) };
    kani::assume(!p.is_null());
    // SAFETY: the allocation is fresh and uniquely owned until f returns.
    let buf = unsafe { crate::slice::from_raw_parts_mut(p.cast::<MaybeUninit<u8>>(), n) };
    paint(buf, kani::any());
    f(buf);
    // SAFETY: no reference escapes f and p came from malloc.
    unsafe { free(p) };
}

pub(super) fn paint(buf: &mut [MaybeUninit<u8>], byte: u8) -> &[u8] {
    // SAFETY: the destination has buf.len() elements of size one. The
    // write initializes every element, and every bit pattern is valid.
    unsafe {
        buf.as_mut_ptr().write_bytes(byte, buf.len());
        buf.assume_init_ref()
    }
}
