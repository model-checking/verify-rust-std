# Challenge 10: `alloc::string::String` (VeriFast), 14 of 15 functions

`original/string.rs` is `library/alloc/src/string.rs`, unchanged. `verified/string.rs` is the version that VeriFast verifies: the same code
with contracts and ghost code. The refinement checker shows that the verified version refines the original. `lib.rs` (the same in `original/`
and `verified/`) makes the file a crate of its own; see "The harness".

Run `bash verify.sh` with the VeriFast that `build-verifast.sh` builds on the PATH. `../string.rs-negative/verify.sh` checks that 69 mutants are
refused. `.github/workflows/verifast-challenge-10.yml` runs all three.

## What is proved
14 of the 15 functions of the challenge, for strings and slices of any length:

| Functions | Notes |
|---|---|
| `insert`, `insert_str`, `split_off`, `leak`, `pop`, `remove` | |
| `drain` | with `Drain`'s `drop`, which removes the range |
| `replace_range` | |
| `into_boxed_str` | |
| `retain` | with the `drop` of its guard `SetLenOnDrop`; see R2 below |
| `from_utf16le`, `from_utf16be` | with the helpers they call (`from_utf16`, `from_utf16_units`, `with_capacity`, `push`) |
| `from_utf16le_lossy`, `from_utf16be_lossy` | with `from_utf16_lossy`, its closure, `push_str` and `String + &str` |

Each is verified against the contract that its Rust type gives a safe function (ownership of the `String` or the slice in, ownership of the
result out). So the `String` stays valid UTF-8, and no call reads or writes memory it does not own. `verify.sh` checks that VeriFast verifies
each of them, with debug assertions on (1844 statements) and off (1833 statements).

Not proved: **`remove_matches`**. Its searcher is reached through `Pattern::into_searcher`, a safe trait, and `iter::from_fn` with a closure that
captures the searcher by `&mut`, which this VeriFast does not support. (That is also the one implementation that VeriFast reports as unchecked,
`<&String as Pattern>::into_searcher`; `verify.sh` checks that it is the only one.)

## What is not covered
- **Paths after a panic** are not checked (`-ignore_unwind_paths`).
- **Functions without a contract are skipped** (`-skip_specless_fns`): trait impls and helpers in the file that none of the 14 needs to be
  verified, such as `Drain::next` or the `From` impls.
- **Big-endian targets.** On a little-endian target `cfg!(target_endian = "big")` is a constant, so only the little-endian paths of
  `from_utf16le`/`from_utf16be` are explored.
- **Results beyond safety**, for example that `remove` returns the char it removed. That rests on the comparison with the original code.
- **The three lossy functions rest on unverified code of this file.** `from_utf16_lossy`, `from_utf16le_lossy` and `from_utf16be_lossy` call
  `collect()` into a `String`. S20f (below) takes that `collect` on trust: it runs this file's own `FromIterator<char> for String`,
  `FromCharIterSpec`, `Extend<char> for String` and `SpecExtendChars::spec_extend_into`, none of which is verified. So the safety of these three
  rests on that code being correct. S20f's result type `B` is not restricted to `String`, although here it is only used with `String`.
- **The sysroot's `core` and `alloc` are the 09-25 toolchain's** (see "The harness"), not this repository's `library/core` and
  `library/alloc`. Method resolution, and the MIR of calls into `core`, come from that older `core`. The refinement checker cannot see this,
  since it uses the same sysroot for `original/` and `verified/`. For everything the 14 functions call, the two agree today; a later change to
  the library could make them differ without `verify.sh` noticing.
- `-allow_dead_code`: the panic branch of the `debug_assert!` in the guard's `drop` is dead, because `new_len <= len` is proved.

## The harness
- **`lib.rs`** declares the crate's features and supplies what `string.rs` uses from the rest of `alloc` that names `alloc`'s own `String`:
  `ToOwned` and `Cow`, `fmt::format`, `str::into_string` and the like, as copies that name this crate's `String` (part T0). None of it is
  verified. The design follows PR #725.
- **The sysroot** (`sysroot/`). `string.rs` defines `String`, and so does the standard `alloc`, as a lang item. So the crate is compiled against a
  sysroot built from the toolchain's `rust-src` with `sysroot/rust-src-2026-09-25.patch`: `alloc` without the `String` lang item and its
  diagnostic items; `Pattern` made an `unsafe trait` in `core` (as it is on the library's main branch); `str::EscapeDefault::into_parts`
  back-ported from main (H1); `Vec::try_extend_from_slice_of_bytes` public (H2) and `str::into_string` `pub(crate)` (H3); and an empty
  `compiler_builtins`. `sysroot/build-sysroot.sh` builds it; nothing is linked. VeriFast takes the sysroot's crates as the standard library
  (its `--sysroot` option), so what is trusted about the standard library is its specifications in VeriFast's `lib.rsspec`, as usual.

## Trusted
**In the proof** (`verify.sh` counts every `assume` and `assume_correct` token, and tests that count on a copy with an extra
`assume (false)`):
- **S9**, the lemma `String_share_ref_initialized`, body `assume(false)`: a share of a `String` comes with the evidence that the reference was made.
  It stands in for a gap in VeriFast's generated contract for `&self`, and is used only in `deref`'s safety proof.
- **S11b**, `<String as Index<I>>::index` is `assume_correct`, for `I = RangeFrom<usize>` only (its precondition). The body is
  `index.index(self.as_str())`; VeriFast has no spec of core's `SliceIndex::index` at a generic `I`.
- **R2**, for `retain`. While `retain` runs, the buffer may hold bytes that are not valid UTF-8 (between the kept prefix and the unread tail), and
  `retain` still reaches them through `Deref`/`DerefMut`, whose bodies call `from_utf8_unchecked(_mut)`. PR #725 raised this point first. Here
  `deref` and `deref_mut` are `assume_correct` with contracts that accept such bytes only with a permit, `String_retain_permit(buf)`, that one
  lemma with body `assume(false)` makes, called once, in `retain` (`verify.sh` checks this). The results claim no validity, so every use that needs
  valid UTF-8 must still prove it. With valid bytes, `deref`'s contract is the one proved before. The two safety proofs of these functions are
  `assume(false)`.

**In VeriFast's library** (`bin/rust/std/lib.rsspec` of the pinned VeriFast; each is marked TRUSTED there). For this challenge:
- `str::is_char_boundary` (S1); `char::encode_utf8_raw_unchecked` (S2, S7); `Vec::split_off` (S3), `Vec::leak` (S4), `Vec::as_slice` (S5);
  `String`'s drop with the `Global` allocator (S6); `Vec`'s byte contents (S8); `Chars::rev` and its `next` (S10a, S10b); `str` indexing from a
  boundary (S11a, S12); `Vec::drain` (S13, S14, S15); `Vec::splice` and `str::bytes` (S16, S17); range lengths (S18); `Vec::into_boxed_slice` and
  `str::from_boxed_utf8_unchecked` (S21, S22); `str::as_mut_ptr` (S23); `Vec::with_capacity` (S24); `char::decode_utf16`, its `into_iter` and
  `next` (S25: a char it yields is a Unicode scalar value); `Cloned`'s ownership (S26).
- `<[u8]>::align_to::<u16>` and its inverse (S19, S19b): the three parts cover the slice; the aligned middle is the same memory read as `u16`
  values, and gives back exactly the original bytes. A shared byte slice's aligned middle is a shared `[u16]` (S27); a shared byte slice of even
  length is a shared `[[u8; 2]]` (S28).
- Safe-signature rules (ownership in, ownership out): `copied`, `map`, `u16::from_le_bytes`/`from_be_bytes`, `Result::unwrap_or` (S20a, S20b,
  S20e); `collect` of `Map<DecodeUtf16<I>, F>` (S20f; for `String` it takes this file's `FromIterator<char>`/`Extend<char>` code on trust, see
  "What is not covered");
  `Vec<u8>::extend_from_slice` appends the slice's bytes (S29).
- A std fn item that passes the checks of the VeriFast change below owns nothing (`close_fn_item_own`, `open_fn_item_own`).
- Opaque declarations, without contracts: `vec::IntoIter`, `vec::Drain`, `vec::Splice`.

## The VeriFast version
`build-verifast.sh` builds VeriFast 26.10 (`f76012fb`) with `verifast-26.10.patch`. The patched `src` and `bin` are those of commit
`8cfe7aa1fe8a90d717644e292cd0be64ae6b1563` of https://github.com/tonygair/verifast (branch `vrs-ch10-fixes-2026-12-24`: `ch10-on-oldx-2026-12-19`
plus three soundness fixes: `&mut *p` through a raw pointer needs the memory; a shared slice's evidence of being alive also borrows each element's
memory; a closure call's lifetimes are held per calling body); the script checks the Git
tree hash of the result. The changes this proof needs, besides the specifications above:
- `--sysroot` in `-rustc_args` replaces the toolchain's sysroot (also in the refinement checker);
- a call of a trait method whose impl rustc resolves to one in the crate is verified against that impl's contract (also with late-bound lifetimes
  of the impl's method);
- `std::mem::drop(x)` of a crate struct with a `Drop` impl and no field that needs drop is verified as a drop of `x` at the call (`retain`'s
  guard);
- `impl Trait` argument types; passing a safe std fn item as a value (`map(u16::from_le_bytes)`);
- the ghost statement `leave_loop();` for a `return` out of a requires/ensures loop (`from_utf16_units`): that path continues with the loop's frame,
  without the loop's postcondition;
- a struct local or parameter whose storage is one whole chunk is freed as such;
- a type predicate of a struct declared inside a function.
`verifast-26.10.patch` carries only the folders `src` and `bin`. The tests of these changes are not in it: they are in `tests/rust` of the
branch `vrs-ch10-fixes-2026-12-24` of https://github.com/tonygair/verifast.

The elided lifetimes of the `from_utf16*` functions are named by VeriFast after rustc's item index (`'__669` to `'__674`). A change elsewhere in
`string.rs` may renumber them; the proof then needs the new names.

## Other work on this challenge
PR #725 (v3risec) has a VeriFast proof of all 15 functions and was opened first. This proof was written separately; `lib.rs`'s harness follows
#725's design, and the point about `retain` and `from_utf8_unchecked` was #725's first.
