// Set the length of the vec when the `SetLenOnDrop` value goes out of scope.
//
// The idea is: The length field in SetLenOnDrop is a local variable
// that the optimizer will see does not alias with any stores through the Vec's data
// pointer. This is a workaround for alias analysis issue #32155
pub(super) struct SetLenOnDrop<'a> {
    len: &'a mut usize,
    local_len: usize,
}

impl<'a> SetLenOnDrop<'a> {
    #[inline]
    pub(super) fn new(len: &'a mut usize) -> Self {
        SetLenOnDrop { local_len: *len, len }
    }

    #[inline]
    pub(super) fn increment_len(&mut self, increment: usize) {
        self.local_len += increment;
    }

    #[inline]
    pub(super) fn current_len(&self) -> usize {
        self.local_len
    }

    #[cfg(all(kani, not(no_global_oom_handling)))]
    pub(super) fn kani_trace_increment_len(&mut self, increment: usize) {
        self.local_len += increment;
        // SAFETY: Kani verification harnesses are single-threaded; record the
        // stack address of `self.local_len` once on the peeled iteration so
        // `extend_trusted`'s loop invariant can observe the closure's exact
        // `SetLenOnDrop` counter without modifying shipped code.
        unsafe {
            crate::vec::verify_ch23::record_extend_trusted_len_ptr(&raw mut self.local_len);
        }
    }
}

impl Drop for SetLenOnDrop<'_> {
    #[inline]
    fn drop(&mut self) {
        *self.len = self.local_len;
    }
}
