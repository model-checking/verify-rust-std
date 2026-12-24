pub(super) trait SliceContains: Sized {
    fn slice_contains(&self, x: &[Self]) -> bool;
}
impl<T: PartialEq> SliceContains for T {
    fn slice_contains(&self, x: &[Self]) -> bool {
        let mut i = 0;
        while i < x.len() {
            if self == &x[i] {
                return true;
            }
            i += 1;
        }
        false
    }
}
