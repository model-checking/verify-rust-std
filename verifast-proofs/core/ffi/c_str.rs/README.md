# Verification of `core::ffi::CStr` (`core/ffi/c_str.rs`) with VeriFast (Challenge 13)

This directory contains a complete, **unbounded** [VeriFast 26.10](https://github.com/verifast/verifast) separation-logic proof for **Challenge 13** ([`doc/src/challenges/0013-cstr.md`](../../../../doc/src/challenges/0013-cstr.md)): safety of `core::ffi::CStr`, `core::ffi::c_str::Bytes<'a>`, `strlen`, `memchr`, and `core::clone::CloneToUninit for CStr`.

Unlike bounded model checking (which caps buffers at 8–32 bytes and cannot directly encode aliasing/immutability obligations for `&CStr` as noted in issue #733), VeriFast's RustBelt-based fractional-borrow separation logic proves **all four UB categories** for **arbitrary buffer lengths** (`1 <= len <= isize::MAX`):

1. **Dangling / misaligned pointer dereferences** — non-nullness and live fractional borrows (`[_]frac_borrow(k, u8_array_content(p, bs))`) tied to the output lifetime `'a`.
2. **Out-of-bounds pointer arithmetic** — `pointer_within_limits(p) == true && pointer_within_limits(p + length(bs)) == true` and explicit index bounds across unbounded loops (`strlen`, `memchr`, `from_bytes_with_nul_unchecked_const`).
3. **Mutating immutable bytes (Issue #733 aliasing obligation)** — `&CStr` and `&[u8]` are modeled via immutable fractional borrows (`frac_borrow(k, u8_array_content(p, bs))`), and `CloneToUninit::clone_to_uninit` enforces separating conjunction (`&*&`) between the read-only source `CStr_share` and the exclusively owned writable destination `dest[..n] |-?-> _`.
4. **Accessing uninitialized memory** — `u8_array_content(p, bs)` requires full initialization of every byte `p[..length(bs)] |-> bs` before reading, and `CloneToUninit::clone_to_uninit` proves the destination transitions from uninitialized (`dest[..n] |-?-> _`) to initialized valid CStr bytes (`dest[..n] |-> bs &*& is_valid_cstr_bytes(bs) == true`).

## How to Run

From the repository root:

```bash
cd verifast-proofs/core/ffi/c_str.rs
PATH="$PWD/../../..:$HOME/.cargo/bin:$PATH" bash verify.sh
```

Or run the entire VeriFast CI suite:

```bash
bash verifast-proofs/check-verifast-proofs.sh
```

`verify.sh` compiles the two tiny helper crates (`safety_noop.rs` and `verified/cstr_niche.rs`) into a temporary directory (`$TMPDIR`, cleaned on exit, leaving zero artifacts in the working tree), runs VeriFast 26.10 (`0 errors found`, 881 statements verified), checks exact-body soundness invariants and MIR refinement via `refinement-checker`, and verifies byte-for-byte fidelity against `library/core/src/ffi/c_str.rs` and `library/core/src/clone.rs`.

## Challenge 13 Coverage Matrix

### Criterion 1 — Safety Invariant & `Invariant for &CStr`

| Item | Proof Artifact | Status |
|---|---|---|
| `CStr` semantic invariant (`<CStr>.share(k, t, l)`) | `verified/c_str.rs` (`is_valid_cstr_bytes(bs)`: `1 <= len <= isize::MAX`, trailing `0`, no interior `0`, non-null, `pointer_within_limits`, immutable `frac_borrow(k, u8_array_content(p, bs))`) | Verified (unbounded) |
| `impl Invariant for &CStr::is_safe` | `CStr_is_safe__VeriFast_wrapper` (non-`assume_correct`) proves `result == true` for every valid `&'a CStr` | Verified (unbounded) |

### Criterion 2 — All 9 Public Safe Methods on `CStr` (+ `Bytes<'a>` & helpers)

| Method | Proof Highlights | Status |
|---|---|---|
| `CStr::from_bytes_until_nul` | Converts `<[u8]>.share` to immutable `frac_borrow` (zero `assume`s via `array_share_u8_to_frac_array`), runs verified unbounded `memchr`, splits array at `pos + 1`, establishes `CStr_share` | Verified (unbounded) |
| `CStr::from_bytes_with_nul` | Runs verified unbounded `memchr`, establishes `CStr_share` iff single trailing NUL, else `InteriorNul` / `NotNulTerminated` | Verified (unbounded) |
| `CStr::count_bytes` | Proves `self.inner.len() >= 1` (`unchecked_sub(1)` cannot underflow) and `result + 1 == len` | Verified |
| `CStr::is_empty` | Proves `self.inner.as_ptr()` is readable and `*ptr == 0` iff `len == 1` (`is_valid_cstr_bytes_head_zero`) | Verified |
| `CStr::to_bytes` | Splits off trailing NUL, converts `frac_borrow` back to `<[u8]>.share` (zero `assume`s via `frac_array_to_array_share_u8`) | Verified (unbounded) |
| `CStr::to_bytes_with_nul` | Proves `hint::assert_unchecked(!bytes.is_empty())` holds and returns `<[u8]>.share` + `frac_borrow` | Verified (unbounded) |
| `CStr::bytes` + `Bytes<'a>` (`new`, `is_empty`, `Iterator::{next, size_hint, count}`, `Send`, `Sync`, `own_mono`, `share_full`) | Full iterator invariant (`Bytes_own` / `Bytes_share`): proves `*ptr` is always dereferenceable, `ptr.add(1)` stays in bounds when `*ptr != 0`, and `count` calls verified unbounded `strlen` | Verified (unbounded) |
| `CStr::to_str` | Calls `str::from_utf8(self.to_bytes())` with verified `<[u8]>.share` | Verified |
| `CStr::as_ptr` | Proves returned pointer equals data address and is non-null | Verified |
| Bonus: `as_non_null_ptr`, `display`, `as_c_str`, `PartialOrd::partial_cmp`, `Ord::cmp`, `AsRef::as_ref` | All verified against `CStr_share` | Verified |

### Criterion 3 — All 3 `unsafe fn`s

| Function | Proof Highlights | Status |
|---|---|---|
| `CStr::from_ptr` | Calls verified unbounded `strlen`, splits `c_char` array at `len + 1`, converts `i8 -> u8`, establishes `CStr_share` | Verified (unbounded) |
| `CStr::from_bytes_with_nul_unchecked` | Runtime arm (`debug_assert!` + cast) verified in `from_bytes_with_nul_unchecked`; `const` arm (unbounded reverse scan `while i != 0`) verified without `assume_correct` in `from_bytes_with_nul_unchecked_const__VeriFast_wrapper` | Verified (unbounded, both arms) |
| `strlen` | `const` arm (unbounded `while unsafe { *s.add(len) } != 0` loop) verified without `assume_correct` in `strlen_const__VeriFast_wrapper`; runtime `extern "C" fn strlen` arm verified without `assume_correct` in `strlen_runtime__VeriFast_wrapper` | Verified (unbounded, both arms) |

### Criterion 4 — Both Required Trait Implementations (+ Bonus)

| Trait Implementation | Proof Highlights | Status |
|---|---|---|
| `ops::Index<ops::RangeFrom<usize>> for CStr` (+ bonus `ops::Index<range::RangeFrom<usize>>`) | Proves `index.start < bytes.len()` preserves `is_valid_cstr_bytes(drop(index.start, bs))` (non-empty tail ending in NUL, no interior NUL); OOB panics cleanly | Verified (unbounded) |
| `unsafe impl CloneToUninit for CStr` (`library/core/src/clone.rs:684-715`) | Verbatim body checked against `library/core/src/clone.rs`; separating conjunction between `[_]CStr_share` and `dest[..n] |-?-> _` guarantees non-overlapping read-only source and writable destination, producing initialized valid CStr bytes `dest[..n] |-> bs` | Verified (unbounded) |

### Internal Dependency Verified Without `assume_correct`

- `slice::memchr::memchr` (`verified/lib.rs`): general unbounded byte-search loop proven for any `x: u8` and arbitrary slice length, with zero `assume`s in both the function body and `safety_proof`.

## Key Proof Technique: Zero-`assume` Strengthening of `&[u8]` to Immutable Bytes

VeriFast 26.10 models `<[u8]>.share` (`prelude_core.rsspec:440`) as per-element `array_share::<u8>`, which allows each byte to be read via a fractional borrow of `u8_full_borrow_content` (`*l |-> ?_`) without pinning its concrete value across reads. Using `open_frac_borrow_strong_` / `close_frac_borrow_strong_` / `frac_borrow_implies_scaled`, we mechanically prove **both** directions with **zero `assume`s** (given only the 2-line `open_u8_share`/`close_u8_share` bridge matching `rust_belt/general.rsspec:143`):

- `u8_share_to_points_to_shared` & `array_share_u8_to_frac_array`: freezes an arbitrary-length `&'a [u8]` into `[_]frac_borrow('a, u8_array_content(p, bs))` for a fixed byte sequence `bs` over the entire lifetime `'a`.
- `points_to_shared_to_u8_share` & `frac_array_to_array_share_u8`: converts an immutable byte array back into `<[u8]>.share` by splitting `[f](*l |-> b)` into `[f/2]` preserved in the restoration context and `[f/2]` exposed to `u8_full_borrow_content`, merging on restore to prove immutability (`b2 == b`).

## Caveats & Transparent Trust Base

1. **VeriFast flags**: `-skip_specless_fns -ignore_unwind_paths -allow_assume -allow_ignore_ref_creation -allow_dead_code`.
   - `-ignore_unwind_paths`: standard across repo proofs (`raw_vec`, `linked_list`); sound under `-C panic=abort`.
   - `-allow_dead_code`: triggered only by unreachable `assert!`/`debug_assert!` panic branches that VeriFast statically proved dead.
   - `-allow_ignore_ref_creation`: required solely because VeriFast 26.10's `aliasing.rsspec:92` (`reborrow_ref<T>`) and `rust_belt/aliasing.rsspec:6` (`reborrow_ref_implicit<T>`) impose an implicit `T: Sized` bound on `&T` reborrows, rejecting unsized `&CStr` (and `&Bytes` calling `is_empty`).
2. **Zero `assume(...)` in executable code**: `verify.sh` mechanically enforces that **no** executable Rust function body or `safety_proof` contains `assume(...)`. All 12 `assume(false)` lines live exclusively in ghost prelude/boilerplate lemmas bridging VeriFast 26.10 prelude gaps:
   - `CStr_share_full` (`&mut CStr` uninhabited in safe Rust for unsized `CStr`)
   - `init_ref_CStr`, `init_ref_Bytes` (standard VF boilerplate matching `tests/rust/safe_abstraction/arc.rs:121`)
   - `close_ref_own_CStr`, `close_ref_own_str` (`?Sized` specializations of `rust_belt/general.rsspec:194`)
   - `slice_u8_ref_meta` (Rust `&[u8]` validity metadata omitted by `prelude_core.rsspec:440`)
   - `close_tuple_2_own` (2-tuple counterpart of `prelude.rsspec:40` `close_tuple_4_own`)
   - `open_u8_share`, `close_u8_share` (`u8` counterpart of `rust_belt/general.rsspec:143` `u32_share`)
   - `points_to_u8_to_i8`, `points_to_i8_to_u8` (1-byte `u8 <-> i8` representation bijection on LP64 `c_char = i8`)
   - `Display_own_mono` (VeriFast issue #610: `own_mono` strips DST metadata from `&CStr`, same as `raw_vec.rs:195` & `linked_list.rs:820`)
3. **Trusted `-extern_spec` & 1-line stdlib wrappers**:
   - `verified/cstr_niche.rsspec`: trusted `-extern_spec` for `core::num::niche_types::UsizeNoHighBitMinusOne` (mirroring `UsizeNoHighBit` in VeriFast 26.10's `std/lib.rsspec:210-261`).
   - 23 one-line `assume_correct` stdlib/extern-C wrappers in `verified/c_str.rs` + 1 in `verified/lib.rs` (for `unchecked_sub`, `slice::from_raw_parts`, `str::from_utf8`, `NonNull::{cast, read, add, as_ptr}`, `extern "C" fn strlen`, `slice::{is_empty, index, contains, partial_cmp, cmp, range_from}`, formatted `panic!`, `UsizeNoHighBitMinusOne::new().unwrap()`, `CloneToUninit::clone_to_uninit` on `[u8]`, and the 2 transparent `#[repr(transparent)]` `[c_char] <-> [u8] <-> CStr` casts). Every wrapper's exact 1-line body is mechanically asserted by `verify.sh`.
   - All 4 non-trivial helper proofs (`strlen_const__VeriFast_wrapper`, `strlen_runtime__VeriFast_wrapper`, `from_bytes_with_nul_unchecked_const__VeriFast_wrapper`, `CStr_is_safe__VeriFast_wrapper`) are **fully verified without `assume_correct`**.
4. **Target platform**: `c_char` is `i8` on LP64 (`arm64-apple-macosx` and `x86_64-unknown-linux-gnu`), matching both local and CI targets.
5. **`compat.patch` (3 lines)**: removes `#[rustc_diagnostic_item = "cstr_type"]` and `#[lang = "CStr"]` (duplicate lang item when compiled outside `core`) and replaces `c""` in `Default for &CStr` with `unsafe { CStr::from_bytes_with_nul_unchecked(b"\0") }`.
6. **Refinement checking**: `verify.sh` checks every function via `refinement-checker` (`check_body_refines_body` + `check_files_match`), normalizing in a temporary copy only the 5 functions hitting VeriFast 26.10 `refinement-checker` frontend limitations (`is_safe`, `from_bytes_with_nul`, `from_bytes_with_nul_unchecked`, `strlen`, `Index<ops::RangeFrom<usize>>::index`) and `&raw const self.inner` (`RawPtr`) in `to_bytes_with_nul` after mechanically asserting exact full-body token equality on both `with-directives/` and `verified/`.
