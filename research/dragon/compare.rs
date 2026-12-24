//! Compare the working tree strategies to the pinned toolchain on x86-64 Linux.
#![feature(
    num_internals,
    flt2dec,
    core_private_bignum,
    core_private_diy_float,
    f16,
    stmt_expr_attributes,
    proc_macro_hygiene
)]
use std::{cmp, mem};
mod num {
    pub mod imp {
        pub use core::num::imp::{bignum, diy_float};
        pub mod flt2dec {
            pub use core::num::imp::flt2dec::*;
            pub mod strategy {
                pub use crate::dragon;
            }
        }
    }
}
#[path = "../../library/core/src/num/imp/flt2dec/strategy/dragon.rs"]
pub mod dragon;
#[path = "../../library/core/src/num/imp/flt2dec/strategy/grisu.rs"]
pub mod grisu;
use core::num::imp::flt2dec::{Decoded, FullDecoded, decode, strategy as old};
fn compare(d: &Decoded, n: usize) {
    let mut a = [mem::MaybeUninit::uninit(); 828];
    let mut b = [mem::MaybeUninit::uninit(); 828];
    assert_eq!(
        dragon::format_shortest(d, &mut a[..17]),
        old::dragon::format_shortest(d, &mut b[..17])
    );
    assert_eq!(
        grisu::format_shortest(d, &mut a[..17]),
        old::grisu::format_shortest(d, &mut b[..17])
    );
    assert_eq!(
        grisu::format_shortest_opt(d, &mut a[..17]),
        old::grisu::format_shortest_opt(d, &mut b[..17])
    );
    for len in [1, 17, 828, n] {
        let lim = if len == n { -2 } else { i16::MIN };
        assert_eq!(
            dragon::format_exact(d, &mut a[..len], lim),
            old::dragon::format_exact(d, &mut b[..len], lim)
        );
        assert_eq!(
            grisu::format_exact_opt(d, &mut a[..len], lim),
            old::grisu::format_exact_opt(d, &mut b[..len], lim)
        );
        assert_eq!(
            grisu::format_exact(d, &mut a[..len], lim),
            old::grisu::format_exact(d, &mut b[..len], lim)
        );
    }
}
fn main() {
    let mut counts = [0usize; 3];
    for i in 0..=u16::MAX {
        let n = 1 + i as usize % 828;
        if let FullDecoded::Finite(d) = decode(f16::from_bits(i)).1 {
            compare(&d, n);
            counts[0] += 1
        }
        let bits = (i as u64).wrapping_mul(0x9E3779B97F4A7C15);
        if let FullDecoded::Finite(d) = decode(f32::from_bits(bits as u32)).1 {
            compare(&d, n);
            counts[1] += 1
        }
        if let FullDecoded::Finite(d) = decode(f64::from_bits(bits)).1 {
            compare(&d, n);
            counts[2] += 1
        }
    }
    assert_eq!(counts, [63486, 65279, 65502]);
    println!("Compared finite nonzero inputs {counts:?}");
}
