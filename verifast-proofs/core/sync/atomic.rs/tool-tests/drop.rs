#![no_std]

pub unsafe fn finish<T>(_value: T)
//@ req thread_token(currentThread) &*& <T>.own(currentThread, _value);
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{
}

#[cfg(test)]
mod tests {
    extern crate std;

    use core::cell::Cell;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    struct PanickingDrop<'a>(&'a Cell<u32>);

    impl Drop for PanickingDrop<'_> {
        fn drop(&mut self) {
            self.0.set(1);
            panic!("destructor");
        }
    }

    #[test]
    fn destructor_can_unwind_through_finish() {
        let count = Cell::new(0);
        let result = catch_unwind(AssertUnwindSafe(|| unsafe { super::finish(PanickingDrop(&count)) }));
        assert!(result.is_err());
        assert_eq!(count.get(), 1);
    }
}
