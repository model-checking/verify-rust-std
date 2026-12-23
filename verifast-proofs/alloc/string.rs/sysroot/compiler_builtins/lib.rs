// Empty stand-in for compiler_builtins: alloc names the crate, but type checking and
// VeriFast never link it, so it needs no contents.
#![no_std]
#![feature(compiler_builtins, staged_api)]
#![compiler_builtins]
#![stable(feature = "rust1", since = "1.0.0")]
