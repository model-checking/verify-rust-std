// Standalone Miri reproducer for upstream Rust bug rust-lang/rust#166918
// (not executed by verifast.yml CI; requires a nightly toolchain with Miri).
//
// On targets where `EMULATE_ATOMIC_BOOL` is true (`riscv32`, `riscv64`,
// `loongarch32`, `loongarch64`), `AtomicBool::compare_exchange` and
// `AtomicBool::compare_exchange_weak` unconditionally execute an atomic RMW
// (`fetch_or(false)` or `swap(new)`) even when the comparison fails and
// returns `Err(old)`. Per `core::sync::atomic`'s documented memory model, a
// failed compare-exchange is not a write and must not race with an
// unsynchronized non-atomic read of the same byte.
//
// Reproduce in a disposable Cargo binary crate containing this file as `src/main.rs`:
//   cargo +nightly miri run --target x86_64-unknown-linux-gnu       # PASS (exit 0)
//   cargo +nightly miri run --target riscv64gc-unknown-linux-gnu    # Data race UB (exit 1)
//   cargo +nightly miri run --target loongarch64-unknown-linux-gnu  # Data race UB (exit 1)
//
// Changing line 32 to `compare_exchange(true, false, Relaxed, Relaxed)` or
// `compare_exchange_weak(true, true, Relaxed, Relaxed)` reproduces the same
// data race on RISC-V 64 / LoongArch 64 while passing on x86-64.

use std::sync::Barrier;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::thread;

fn main() {
    let flag = AtomicBool::new(false);
    let barrier = Barrier::new(2);
    thread::scope(|s| {
        s.spawn(|| {
            barrier.wait();
            // `flag` is always `false`, so comparing against `true` is guaranteed to fail.
            let res = flag.compare_exchange(true, true, Relaxed, Relaxed);
            assert_eq!(res, Err(false));
        });
        s.spawn(|| {
            barrier.wait();
            // Concurrent non-atomic read of the same byte; permitted with failed CAS per std docs.
            let val = unsafe { *flag.as_ptr() };
            assert!(!val);
        });
    });
}
