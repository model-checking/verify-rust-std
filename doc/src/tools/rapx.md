# RAPx

[RAPx](https://github.com/safer-rust/RAPx) is a lightweight tool for checking
safety requirements around `unsafe` Rust APIs. The main user effort is adding
contracts to unsafe APIs with attributes such as `#[rapx::requires(...)]` and,
when needed, marking targets with `#[rapx::verify]`. RAPx then collects the
unsafe call sites, resolves the contracts for their callees, and runs the
verification automatically. It does not require a proof harness or a separate
test driver for each target.

The current verifier works with RAPx's built-in safety tags, such as
`ValidPtr`, `InBound`, `Align`, `Init`, `Typed`, `NonNull`, `NonOverlap`, and
`ValidNum`. Properties outside this tag set need to be expressed with the
supported tags or added to RAPx before the verifier can check them.

RAPx runs on MIR. For each unsafe checkpoint, it extracts paths, keeps the
statements needed for the property being checked, executes those statements
symbolically, and asks an SMT solver to prove the obligation. The report marks
each property as `Proved`, `Failed`, or `Unknown`, and each target as `SOUND`,
`LIKELY SOUND`, `UNSOUND`, or `UNKNOWN`. A `LIKELY SOUND` result means the
checks passed with limited coverage. RAPx reports loop proofs separately
and may use an unproved invariant as an assumption.

The CI job summary shows RAPx's per-crate report. It lists each
`LIKELY SOUND` target with its analysis limits and reports assumed or
unproved loop contracts separately.

The RAPx Book has more detail on
[verification modes](https://safer-rust.github.io/RAPx-Book/9.1-overview.html),
[target collection](https://safer-rust.github.io/RAPx-Book/9.2-collection.html),
[safety contracts](https://safer-rust.github.io/RAPx-Book/9.3-contracts.html),
and the [verification pipeline](https://safer-rust.github.io/RAPx-Book/9.4-pipeline.html).

## Installation

Use the Rust toolchain pinned in `rust-toolchain.toml` and the
[Z3 5.5.0](https://github.com/Z3Prover/z3/releases/tag/z3-5.5.0) development library.
On Linux, make sure `pkg-config` can find `z3.pc` and the dynamic linker
can find `libz3.so`.

Run the following commands from the repository root. On beta and stable
toolchains, `RUSTC_BOOTSTRAP=1` lets RAPx use rustc internals and `-Z` flags.

```bash
rustup toolchain install --profile minimal
export RUSTC_BOOTSTRAP=1
cargo install rapx --version 0.8.81 --locked
```

For other installation options, see the
[RAPx installation guide](https://safer-rust.github.io/RAPx-Book/2-install.html).

## Usage

RAPx has two verification modes.

In `scan` mode, RAPx scans the crate and selects functions whose bodies contain
unsafe blocks, plus methods on structs with `#[rapx::invariant(...)]`
annotations:

```bash
cargo rapx verify --mode scan
```

In `targeted` mode, RAPx verifies only functions marked with `#[rapx::verify]`:

```bash
cargo rapx verify --mode targeted
```

The annotations can be hidden from normal Rust builds with `cfg_attr`. Challenge
17 annotates slice functions this way:

```rust
#[cfg_attr(rapx, rapx::verify)]
#[cfg_attr(rapx, rapx::requires(InBound(self, index)))]
pub const unsafe fn get_unchecked<I>(&self, index: I) -> &I::Output
where
    I: [const] SliceIndex<Self>,
{
    unsafe { &*index.get_unchecked(self) }
}
```

Unsafe callees can carry the contracts that callers must satisfy. For example,
`slice::from_raw_parts` records pointer, initialization, lifetime, aliasing,
alignment, and size requirements:

```rust
#[cfg_attr(rapx, rapx::requires(NonNull(data)))]
#[cfg_attr(rapx, rapx::requires(ValidPtr(data, T, len)))]
#[cfg_attr(rapx, rapx::requires(Init(data, T, len)))]
#[cfg_attr(rapx, rapx::requires(Alive(data, 'a)))]
#[cfg_attr(rapx, rapx::requires(Alias(data)))]
#[cfg_attr(rapx, rapx::requires(Align(data, T)))]
#[cfg_attr(rapx, rapx::requires(ValidNum(size_of(T) * len <= isize::MAX)))]
pub const unsafe fn from_raw_parts<'a, T>(data: *const T, len: usize) -> &'a [T] {
    // ...
}
```

RAPx reads contracts from direct annotations, trait method annotations, and a
JSON table for standard-library functions. If a callee has no contract attached,
RAPx can also follow a short unsafe call chain and use contracts from a deeper
callee.

## Using RAPx to verify the Rust Standard Library

The [RAPx workflow](https://github.com/model-checking/verify-rust-std/blob/main/.github/workflows/rapx.yml)
verifies the slice module for challenge 17. To run the same check locally,
start at the repository root with submodules initialized.

```bash
export RUSTC_BOOTSTRAP=1
export RAPX_SYSROOT="$(rustc --print sysroot)"
export LD_LIBRARY_PATH="$RAPX_SYSROOT/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
export RUSTFLAGS="--cfg=rapx -Aduplicate_features -Zcrate-attr=feature(register_tool) -Zcrate-attr=register_tool(rapx)"
export __CARGO_TESTS_ONLY_SRC_ROOT="$(pwd)/library"

cd library/core
set -o pipefail
cargo rapx verify --module slice --mode targeted 2>&1 | tee /tmp/rapx-output.txt
```

`--module slice` restricts the run to `core::slice`. `--mode targeted` tells
RAPx to check only functions carrying `#[cfg_attr(rapx, rapx::verify)]`.
Without `--cfg=rapx`, the `cfg_attr` annotations do not expand and RAPx will
not see those targets.

To inspect what RAPx will verify without running the full verifier, use:

```bash
cargo rapx verify --module slice --mode targeted --prepare-targets
```

To inspect how contracts are resolved and expanded into concrete obligations,
use:

```bash
cargo rapx verify --module slice --mode targeted --debug-contracts
```
