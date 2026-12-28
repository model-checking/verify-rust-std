use std::collections::VecDeque;

#[cfg(not(vec_deque_unwind))]
fn main() {
    growth();
    shrink();
    rearrange();
    drain();
    aligned_zst();
    exhausted_into_iter();
}

#[cfg(not(vec_deque_unwind))]
fn wrapped() -> VecDeque<i32> {
    let mut deque = VecDeque::with_capacity(8);
    assert_eq!(deque.capacity(), 8);
    deque.extend(0..8);
    for front in 0..3 {
        assert_eq!(deque.pop_front(), Some(front));
        deque.push_back(front + 8);
    }
    assert_eq!(deque.as_slices(), (&[3, 4, 5, 6, 7][..], &[8, 9, 10][..]));
    deque
}

#[cfg(not(vec_deque_unwind))]
fn growth() {
    let mut empty = VecDeque::new();
    assert_eq!(empty.pop_front(), None);
    empty.push_back(1);
    empty.push_front(0);
    assert_eq!(empty, [0, 1]);

    let mut full = VecDeque::with_capacity(2);
    full.extend([0, 1]);
    assert_eq!(full.len(), full.capacity());
    full.push_front(-1);
    assert_eq!(full, [-1, 0, 1]);

    let mut deque = wrapped();
    deque.reserve_exact(1);
    assert!(deque.capacity() >= 9);
    deque.try_reserve_exact(12).unwrap();
    assert!(deque.capacity() >= 20);
    assert!(deque.try_reserve_exact(usize::MAX).is_err());
    assert_eq!(deque, [3, 4, 5, 6, 7, 8, 9, 10]);

    let mut amortized = wrapped();
    amortized.push_back(11);
    assert_eq!(amortized, [3, 4, 5, 6, 7, 8, 9, 10, 11]);
}

#[cfg(not(vec_deque_unwind))]
fn shrink() {
    let mut contiguous = VecDeque::with_capacity(16);
    contiguous.extend(0..6);
    contiguous.drain(..2);
    contiguous.shrink_to(5);
    assert!((5..16).contains(&contiguous.capacity()));
    assert_eq!(contiguous, [2, 3, 4, 5]);

    let mut deque = wrapped();
    assert_eq!(deque.pop_front(), Some(3));
    assert_eq!(deque.pop_back(), Some(10));
    assert!(!deque.as_slices().1.is_empty());
    deque.shrink_to(6);
    assert_eq!(deque.capacity(), 6);
    assert_eq!(deque, [4, 5, 6, 7, 8, 9]);
}

#[cfg(not(vec_deque_unwind))]
fn rearrange() {
    let mut deque = wrapped();
    let mut tail = deque.split_off(4);
    assert_eq!(deque, [3, 4, 5, 6]);
    assert_eq!(tail, [7, 8, 9, 10]);
    deque.append(&mut tail);
    assert!(tail.is_empty());
    let slice = deque.make_contiguous();
    assert_eq!(slice, [3, 4, 5, 6, 7, 8, 9, 10]);
    slice[0] = 13;
    assert!(deque.as_slices().1.is_empty());
    deque.rotate_left(3);
    assert_eq!(deque, [6, 7, 8, 9, 10, 13, 4, 5]);
    deque.rotate_right(2);
    assert_eq!(deque, [4, 5, 6, 7, 8, 9, 10, 13]);
    deque.retain_mut(|n| {
        *n += 1;
        *n % 2 == 0
    });
    assert_eq!(deque, [6, 8, 10, 14]);
}

#[cfg(not(vec_deque_unwind))]
fn drain() {
    use std::cell::Cell;

    struct Tracked<'a>(usize, &'a [Cell<usize>; 8]);
    impl Drop for Tracked<'_> {
        fn drop(&mut self) {
            self.1[self.0].set(self.1[self.0].get() + 1);
        }
    }

    let counts = std::array::from_fn(|_| Cell::new(0));
    let mut deque = VecDeque::with_capacity(8);
    deque.extend((0..8).map(|n| Tracked(n, &counts)));
    for _ in 0..3 {
        let front = deque.pop_front().unwrap();
        deque.push_back(front);
    }
    {
        let mut drained = deque.drain(1..7);
        assert_eq!(drained.size_hint(), (6, Some(6)));
        assert_eq!(drained.next().unwrap().0, 4);
        assert_eq!(drained.next_back().unwrap().0, 1);
        assert_eq!(drained.next().unwrap().0, 5);
        assert_eq!(drained.size_hint(), (3, Some(3)));
    }
    assert_eq!(deque.iter().map(|item| item.0).collect::<Vec<_>>(), [3, 2]);
    assert_eq!(counts.each_ref().map(Cell::get), [1, 1, 0, 0, 1, 1, 1, 1]);
    drop(deque);
    assert_eq!(counts.each_ref().map(Cell::get), [1; 8]);

    let counts = std::array::from_fn(|_| Cell::new(0));
    let mut deque: VecDeque<_> = (0..6).map(|n| Tracked(n, &counts)).collect();
    let mut drained = deque.drain(2..5);
    assert_eq!(drained.next_back().unwrap().0, 4);
    std::mem::forget(drained);
    assert_eq!(deque.iter().map(|item| item.0).collect::<Vec<_>>(), [0, 1]);
    deque.push_back(Tracked(6, &counts));
    drop(deque);
    assert_eq!(counts.each_ref().map(Cell::get), [1, 1, 0, 0, 1, 0, 1, 0]);
}

#[cfg(not(vec_deque_unwind))]
fn aligned_zst() {
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    #[repr(align(4096))]
    struct Aligned;
    static DROPS: AtomicUsize = AtomicUsize::new(0);
    impl Drop for Aligned {
        fn drop(&mut self) {
            assert_eq!(std::ptr::from_mut(self).addr() % 4096, 0);
            DROPS.fetch_add(1, Relaxed);
        }
    }

    assert_eq!(size_of::<Aligned>(), 0);
    let mut deque = VecDeque::new();
    deque.push_front(Aligned);
    deque.push_back(Aligned);
    deque.push_back(Aligned);
    assert_eq!(deque.capacity(), usize::MAX);
    assert_eq!(deque.make_contiguous().as_ptr().addr() % 4096, 0);
    let mut tail = deque.split_off(1);
    deque.append(&mut tail);
    drop(deque.drain(1..2).next_back());
    deque.truncate(1);
    assert_eq!(DROPS.load(Relaxed), 2);
    drop(deque);
    assert_eq!(DROPS.load(Relaxed), 3);
}

#[cfg(not(vec_deque_unwind))]
fn exhausted_into_iter() {
    let mut seed = Vec::with_capacity(4);
    seed.extend([0, 1, 2, 3]);
    assert_eq!(seed.len(), seed.capacity());
    let cap = seed.capacity();
    let base = seed.as_ptr();
    let mut into_iter = seed.into_iter();
    while into_iter.next().is_some() {}
    let mut deque: VecDeque<_> = into_iter.collect();
    assert!(deque.is_empty());
    assert_eq!(deque.capacity(), cap);
    deque.extend(0..cap);
    assert_eq!(deque.as_slices().0.as_ptr(), base);
    assert_eq!(deque.range(..cap).copied().collect::<Vec<_>>(), [0, 1, 2, 3]);
    assert_eq!(deque.pop_back(), Some(3));
}

#[cfg(vec_deque_unwind)]
fn main() {
    use std::cell::Cell;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    let mut overflow = VecDeque::from([1, 2]);
    assert!(catch_unwind(AssertUnwindSafe(|| overflow.reserve_exact(usize::MAX))).is_err());
    assert_eq!(overflow, [1, 2]);

    struct Tracked<'a>(usize, &'a Cell<usize>);
    impl Drop for Tracked<'_> {
        fn drop(&mut self) {
            self.1.set(self.1.get() + 1);
        }
    }

    let drops = Cell::new(0);
    let mut deque = VecDeque::with_capacity(4);
    deque.push_back(Tracked(0, &drops));
    let mut calls = 0;
    let result = catch_unwind(AssertUnwindSafe(|| {
        deque.resize_with(6, || {
            calls += 1;
            if calls == 3 {
                std::panic::panic_any(calls);
            }
            Tracked(calls, &drops)
        });
    }));
    assert_eq!(*result.unwrap_err().downcast::<usize>().unwrap(), 3);
    assert_eq!(deque.iter().map(|item| item.0).collect::<Vec<_>>(), [0, 1, 2]);
    assert_eq!(drops.get(), 0);
    deque.push_back(Tracked(3, &drops));
    drop(deque);
    assert_eq!(drops.get(), 4);
}
