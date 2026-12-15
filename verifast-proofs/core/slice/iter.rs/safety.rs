// The four attributes in the snapshot describe contracts for other tools.
// They have no effect on the executable Rust in this proof.
extern crate proc_macro;
use proc_macro::TokenStream;

macro_rules! attribute {
    ($name:ident) => {
        #[proc_macro_attribute]
        pub fn $name(_: TokenStream, item: TokenStream) -> TokenStream {
            item
        }
    };
}

attribute!(requires);
attribute!(ensures);
attribute!(loop_invariant);
attribute!(invariant);
