pub(super) trait SpecFill<T> {
    fn spec_fill(&mut self, value: T);
}
impl<T: Clone> SpecFill<T> for [T] {
    fn spec_fill(&mut self, value: T) {
        let mut i = 0;
        while i < self.len() {
            self[i] = value.clone();
            i += 1;
        }
    }
}
