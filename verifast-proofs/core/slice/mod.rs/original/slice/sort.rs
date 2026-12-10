pub mod unstable {
    pub fn sort<T, F: FnMut(&T, &T) -> bool>(_v: &mut [T], _is_less: &mut F) {}
    pub fn partial_sort<T, R, F: FnMut(&T, &T) -> bool>(_v: &mut [T], _range: R, _is_less: F) {}
}
pub mod select {
    pub fn partition_at_index<T, F: FnMut(&T, &T) -> bool>(
        v: &mut [T],
        index: usize,
        _is_less: F,
    ) -> (&mut [T], &mut T, &mut [T]) {
        let (l, r) = v.split_at_mut(index);
        let (m, r) = r.split_at_mut(1);
        (l, &mut m[0], r)
    }
}
