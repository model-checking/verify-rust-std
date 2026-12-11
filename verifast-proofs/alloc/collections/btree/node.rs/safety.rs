use proc_macro::TokenStream;
extern crate proc_macro;
#[proc_macro_attribute]
pub fn requires(_: TokenStream, item: TokenStream) -> TokenStream { item }

#[proc_macro_attribute]
pub fn ensures(_: TokenStream, item: TokenStream) -> TokenStream { item }

#[proc_macro_attribute]
pub fn loop_invariant(_: TokenStream, item: TokenStream) -> TokenStream { item }
