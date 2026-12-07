extern crate proc_macro;
use proc_macro::TokenStream;

/// No-op replacement for `library/contracts/safety`'s `#[requires]` / `#[ensures]`
/// matching `library/contracts/safety/src/runtime.rs` when `not(kani_host)`.
#[proc_macro_attribute]
pub fn requires(_attr: TokenStream, item: TokenStream) -> TokenStream {
    item
}

#[proc_macro_attribute]
pub fn ensures(_attr: TokenStream, item: TokenStream) -> TokenStream {
    item
}
