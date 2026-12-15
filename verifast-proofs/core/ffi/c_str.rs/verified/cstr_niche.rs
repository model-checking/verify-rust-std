#![allow(internal_features)]
#![feature(temporary_niche_types)]
#![no_std]
// Zero-overhead re-export of `core::num::niche_types::UsizeNoHighBitMinusOne` for VeriFast `-extern_spec`
// (VeriFast 26.10's `std/lib.rsspec` includes `UsizeNoHighBit` but not `UsizeNoHighBitMinusOne`).
pub use core::num::niche_types::UsizeNoHighBitMinusOne;
