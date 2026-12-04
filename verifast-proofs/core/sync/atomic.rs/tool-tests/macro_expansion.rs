#![allow(dead_code)]

// Coverage test for a contract in a macro that emits inherent impls,
// as used by core's atomic_int!. The runner changes only the second argument.
struct Atomic<T>(T);

macro_rules! atomic_int_probe {
    ($ty:ty, $returned:expr) => {
        impl Atomic<$ty> {
            unsafe fn expansion() -> u32
            //@ req true;
            //@ ens result == 0;
            //@ on_unwind_ens false;
            {
                $returned
            }
        }
    }
}

atomic_int_probe!(u8, 0);
atomic_int_probe!(u32, 0);
