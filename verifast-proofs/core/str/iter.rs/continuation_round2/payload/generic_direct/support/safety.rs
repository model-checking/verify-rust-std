//! No-op `safety` attribute macros: same behaviour as verify-rust-std
//! library/contracts/safety/src/runtime.rs (non-Kani build), without its crates.io dependencies.
extern crate proc_macro;
use proc_macro::TokenStream;

/// `#[requires(..)]`: returns the item unchanged.
#[proc_macro_attribute]
pub fn requires(_attr: TokenStream, item: TokenStream) -> TokenStream { item }
/// `#[ensures(..)]`: returns the item unchanged.
#[proc_macro_attribute]
pub fn ensures(_attr: TokenStream, item: TokenStream) -> TokenStream { item }

#[proc_macro_attribute]
pub fn loop_invariant(_attr: TokenStream, item: TokenStream) -> TokenStream { item }
