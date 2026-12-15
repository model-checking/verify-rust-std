//! Diagnostic entry into the actual selected std overwrite implementation.
//! This library function is compiled only, never executed by the audit.
pub fn native_fill_route(s: &mut [u8], value: u8) {
    s.fill(value)
}
