#![no_std]
#![no_main]

use core::alloc::{GlobalAlloc, Layout};
use core::ffi::c_void;
use core::ptr::{self, NonNull};
use core::sync::atomic::{AtomicUsize, Ordering};

use alloc_probe::alloc::{AllocError, Allocator, Global};
use alloc_probe::vec::Vec;

// SAFETY: Standard C library allocation and process-termination entry points on Unix targets.
#[link(name = "c")]
unsafe extern "C" {
    fn posix_memalign(out: *mut *mut c_void, align: usize, size: usize) -> i32;
    fn free(p: *mut c_void);
    fn abort() -> !;
}

struct SystemAllocator;

struct OverAlloc;

static DEALLOCATED_SIZE: AtomicUsize = AtomicUsize::new(0);

// SAFETY: `OverAlloc` delegates to `Global` with a 16-byte block for 8-byte requests and
// accepts any fitting deallocation layout in `8..=16` bytes with alignment 1.
unsafe impl Allocator for OverAlloc {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout != Layout::new::<[u8; 8]>() {
            return Err(AllocError);
        }
        Global.allocate(Layout::new::<[u8; 16]>())
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        assert!(layout.align() == 1 && (8..=16).contains(&layout.size()));
        DEALLOCATED_SIZE.store(layout.size(), Ordering::Relaxed);
        // SAFETY: `ptr` came from `OverAlloc::allocate`, which allocated a 16-byte `Global` block.
        unsafe { Global.deallocate(ptr, Layout::new::<[u8; 16]>()) }
    }
}

#[global_allocator]
static ALLOCATOR: SystemAllocator = SystemAllocator;

// SAFETY: `posix_memalign` returns memory aligned to at least `layout.align()` and `free`
// releases pointers returned by `posix_memalign`.
unsafe impl GlobalAlloc for SystemAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let mut p = ptr::null_mut();
        let alignment = layout.align().max(size_of::<*mut c_void>());
        // SAFETY: `alignment` is a power-of-two multiple of `size_of::<*mut c_void>()` and `&mut p` is valid.
        if unsafe { posix_memalign(&mut p, alignment, layout.size()) } == 0 {
            p.cast()
        } else {
            ptr::null_mut()
        }
    }

    unsafe fn dealloc(&self, p: *mut u8, _: Layout) {
        // SAFETY: `p` was allocated by `posix_memalign` in `SystemAllocator::alloc`.
        unsafe { free(p.cast()) }
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    // SAFETY: Aborting the process is always sound inside the panic handler.
    unsafe { abort() }
}

// The prebuilt core rlib references the personality even for a panic=abort binary.
#[unsafe(no_mangle)]
pub extern "C" fn rust_eh_personality() -> ! {
    // SAFETY: This binary is compiled with `panic=abort`; unwinding must terminate immediately.
    unsafe { abort() }
}

fn growth() -> bool {
    let mut v = Vec::with_capacity(1);
    v.push(0x35_u8);
    if v.capacity() != 1 {
        return false;
    }
    v.push(0xa7);
    if v.as_slice() != [0x35, 0xa7] || v.capacity() < 2 {
        return false;
    }
    let before = v.capacity();
    v.reserve(before);
    v.capacity() >= 2 + before && v.as_slice() == [0x35, 0xa7]
}

fn fitting() -> bool {
    let block = OverAlloc.allocate(Layout::new::<[u8; 8]>()).unwrap();
    assert_eq!(block.len(), 16);
    let data = block.cast::<u8>();
    let prefix = [0x35, 0xa7, 0x91];
    // SAFETY: `data` points to a newly allocated 16-byte block and `prefix` has 3 distinct stack bytes.
    unsafe { data.as_ptr().copy_from_nonoverlapping(prefix.as_ptr(), prefix.len()) };
    // SAFETY: `data` was allocated by `OverAlloc` with requested 8 bytes and actual 16 bytes;
    // capacity 12 fits that allocation and the first 3 bytes are initialized.
    let v = unsafe { Vec::from_parts_in(data, 3, 12, OverAlloc) };
    let valid = v.as_ptr() == data.as_ptr() && v.capacity() == 12 && v.as_slice() == prefix;
    drop(v);
    valid && DEALLOCATED_SIZE.load(Ordering::Relaxed) == 12
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    if !growth() {
        return 1;
    }
    if !fitting() {
        return 2;
    }
    let mut left = Vec::from([0x11_u8, 0x22, 0x33, 0x44]);
    let mut right = left.split_off(1);
    if left.as_slice() != [0x11] || right.as_slice() != [0x22, 0x33, 0x44] {
        return 3;
    }
    if right.swap_remove(0) != 0x22 || right.as_slice() != [0x44, 0x33] {
        return 4;
    }
    i32::from(right.swap_remove(1) != 0x33 || right.as_slice() != [0x44])
}
