//! Identity stand-in for the `safety` contract-attribute crate, used only when
//! staging the alloc crate for VeriFast. Every attribute returns the item unchanged,
//! so runtime code is unaffected; contracts are expressed in VeriFast annotations.
extern crate proc_macro;
use proc_macro::TokenStream;
macro_rules! identity { ($($n:ident),*) => { $( #[proc_macro_attribute] pub fn $n(_a: TokenStream, item: TokenStream) -> TokenStream { item } )* } }
identity!(requires, ensures, loop_invariant, loop_modifies, loop_decreases);
