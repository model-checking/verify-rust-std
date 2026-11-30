extern crate proc_macro;
use proc_macro::TokenStream;
#[proc_macro_attribute]
pub fn requires(_: TokenStream, item: TokenStream) -> TokenStream {
    item
}
#[proc_macro_attribute]
pub fn ensures(_: TokenStream, item: TokenStream) -> TokenStream {
    item
}
#[proc_macro_attribute]
pub fn loop_invariant(_: TokenStream, item: TokenStream) -> TokenStream {
    item
}
#[proc_macro_attribute]
pub fn invariant(_: TokenStream, item: TokenStream) -> TokenStream {
    item
}
#[proc_macro_derive(Invariant)]
pub fn derive_invariant(_: TokenStream) -> TokenStream {
    TokenStream::new()
}
