# Challenge 13 (CStr): a partial proof with VeriFast

`original/ffi/c_str.rs` is `library/core/src/ffi/c_str.rs`, unchanged. `verified/` is a crate with a copy of it, with contracts
and proofs. `verified/lib.rs` is scaffolding: it supplies the `crate::` items that c_str.rs uses (stand-ins for the
core-private `const_eval_select!`, `UsizeNoHighBitMinusOne`, `ByteStr` and `ub_checks`).

- `build-verifast.sh DIR` builds the VeriFast this proof needs: commit 9da284545ebc3f74f3c9784e98f6dd2cfa349572 of
  github.com/tonygair/verifast (branch `match-guards-2026-12-23`; Git tree ced93aac470e699d826a6b2e32f2e511555f5395, which
  the script checks), with its Rust toolchain nightly-2026-09-25. The proof uses three commits of that branch:
  - acb3ca13 (branch `unsized-tail-2026-12-23`): a model of a struct whose last field is a slice, such as CStr. VeriFast
    without it (cfc70522, its parent) refuses this proof.
  - 46a6ebea (branch `ch13-specs-2026-12-23`): the std spec of `memchr` gives the FIRST match (trusted item 1 below), and
    `bin/rust/list.rsspec` gets the fixpoint `mem` (a definition, no lemma). VeriFast acb3ca13 refuses
    `from_bytes_until_nul__VeriFast_copy`.
  - 9da28454: match guards that bind an enum's payload (below, "The match-guard change"). VeriFast 46a6ebea refuses
    `from_bytes_with_nul__VeriFast_copy` at its guard ("Taking the address of this expression is not supported").
- `verify.sh` checks, before VeriFast runs:
  - that no file here or in `../c_str.rs-negative` is a symlink or has a control byte other than tab, line feed and carriage
    return (a NUL ends a line for macOS's awk, which would hide what follows it from the checks), or a non-ASCII character
    other than the six the library's file and this README have (— … U+FFFD and three emoji in comments), so a zero-width
    space, a bidi control, a no-break space or any other format character is refused;
  - that `safety-stub/` holds only `safety.rs`, with the SHA-256 written in verify.sh, and that rustc compiles the proc macro
    from that one file. The proc macro (`#[requires]`, `#[ensures]`, returning the item unchanged) runs on strlen, from_ptr and
    from_bytes_with_nul_unchecked, so a changed one could rewrite the bodies VeriFast verifies. Nothing else takes part in
    compiling the crate: the two command lines are `rustc --crate-type proc-macro safety-stub/safety.rs` and
    `verifast -rustc_args "… --extern safety=<that proc macro> …" verified/lib.rs`; there is no build script, no Cargo and no
    other `--extern`; the rest is the pinned Rust toolchain and the pinned VeriFast tree;
  - that the lines of `verified/` and `safety-stub/` that hold the word `assume` or `assume_correct` are exactly those of
    `expected-assume-lines.txt` (any spelling: the word is found whatever is beside it, and no comment is taken out first);
  - that the whole text of `c_strlen__VeriFast_trusted`, and the definition of `is_cstr` that its contract uses, have the
    SHA-256 written in verify.sh; then it tests these checks and the two below on 25 planted changes (tab, two spaces, a
    line break, `/**/`, a NUL in a comment, a second assume on a `kani::assume` line or on the `assume_correct` line, a
    comment's assume swapped for a ghost one, another file, a `#[requires]` that swaps from_ptr's body for `abort()`, a build
    script beside the stub, a zero-width space inside `assume`, …);
  - that `original/` is the library's file, and that the code of every file of `verified/` differs from it only as
    `verified-differences.txt` says: `ffi/c_str.rs` against `original/ffi/c_str.rs` (each hunk exactly at the lines it
    names; `patch` is not used, as macOS's applies a hunk elsewhere without a word), and `lib.rs` (the crate root, 101 lines
    of code, which has no counterpart in `original/`) in full. Before this, nothing compared `lib.rs`;
  - that rustc's list of the crate's files is `verified/lib.rs` and `verified/ffi/c_str.rs`;
  - that the copies have the library's bodies.

  Then it runs VeriFast with debug assertions on (706 statements) and off (699).
- `../c_str.rs-negative/verify.sh`: 33 mutants, a false postcondition and at least one code bug for each proved function, all
  refused.
- `.github/workflows/verifast-challenge-13.yml` runs the three.

Target aarch64-unknown-linux-gnu, where c_char is u8; verify.sh takes no other target. Options `-skip_specless_fns
-allow_dead_code -allow_assume`. The proof adds two pieces of trusted text, approved 23 Dec 2026 and quoted under "Trusted
text" below; otherwise the trusted parts are those of the VeriFast commit.

## The invariant (criterion 1)

`is_cstr(bs)`: the bytes end with a nul, and have no other nul. VeriFast's ownership of the type is that invariant:
`<CStr>.own(t, v) = is_cstr(slice_elems(v.inner))`, and `<CStr>.share(k, t, l)` is a fractured borrow for `k` of the bytes
with `is_cstr`. Its obligations `CStr_share_mono`, `CStr_share_full` and `init_ref_CStr` are proved. So every `&CStr` that
safe code can hold has bytes that satisfy the invariant.

## Scope

| Function | Kind | Status |
|---|---|---|
| `as_ptr` | safe | proved against its type |
| `count_bytes` | safe | proved against its type, and `result == ptr_len(self) - 1` (the length without the nul) |
| `is_empty` | safe | proved against its type, and `result == (ptr_len(self) - 1 == 0)` |
| `from_bytes_with_nul_unchecked` | unsafe | proved: bytes with the invariant in, a set-up `&CStr` with those bytes out. The run-time (`else`) branch is proved in place; the `if const` branch, which the stand-in macro leaves out, is proved on a copy with the same contract |
| `from_ptr` | unsafe | proved, but see below: it is not proved for any real execution end to end |
| `strlen` | unsafe | the loop of its `if const` branch is proved; its run-time branch (C's `strlen`) is not |
| `to_bytes_with_nul` | safe | checked against its type: the result is shared byte by byte for `'a` (`<[u8]>.share`), and its length is the CStr's; see "Sharing the bytes one by one" |
| `to_bytes` | safe | its body proved on an unsafe copy, with a contract on the bytes; not against its type (see "Not done", 3) |
| `from_bytes_until_nul` | safe | its body proved on a verbatim copy (`from_bytes_until_nul__VeriFast_copy`, unsafe; `verify.sh` checks the body is the library's text): `Ok` iff there is a nul, and then the CStr is the bytes up to and including the FIRST nul; `Err` iff no byte is nul. Uses the std spec of `memchr` (trusted item 1). NOT checked against its safe type |
| `from_bytes_with_nul` | safe | its body proved on a verbatim copy, match guard included (`from_bytes_with_nul__VeriFast_copy`, unsafe, not const; `verify.sh` checks the body is the library's text): `Ok` iff the only nul is the last byte, a set-up `&CStr` with those bytes; `InteriorNul { position }` with the first nul and `position + 1 < len`; `NotNulTerminated` iff no nul. Uses `memchr` (trusted item 1) and the match-guard change (below). NOT checked against its safe type |
| run-time `strlen` and `from_ptr` | unsafe | `strlen_runtime__VeriFast_copy` (strlen's `else` block) and `from_ptr_runtime__VeriFast_copy` (from_ptr's body calling it) are proved, on a TRUSTED contract for C's `strlen` (below) |
| `bytes`, `to_str`, `Index<RangeFrom>`, `CloneToUninit` | | not done |

Seven of the challenge's 14 functions are verified against their types: `as_ptr`, `count_bytes`, `is_empty`, `to_bytes_with_nul`,
`from_bytes_with_nul_unchecked`, `from_ptr` and `strlen` (the last two with the limits given in the table and below).

No bound on the length anywhere. Every function is verified with the paths after a panic (none of them may panic).

`from_ptr`, as verified here, joins `strlen`'s compile-time loop to the run-time branch of `from_bytes_with_nul_unchecked`.
`from_ptr_runtime__VeriFast_copy` is the run-time execution end to end (C's `strlen`, then the run-time branch of
`from_bytes_with_nul_unchecked`), on the trusted contract of C's `strlen`. The all-compile-time execution is not proved end to
end (the `if const` branch of `from_bytes_with_nul_unchecked` is proved on its own copy).

### What "proved on a verbatim copy" means for `from_bytes_until_nul` and `from_bytes_with_nul`

The library's own `from_bytes_until_nul` and `from_bytes_with_nul` are safe fns with no VeriFast contract, so VeriFast skips
them (`-skip_specless_fns`). What is proved is a copy of each: an `unsafe fn` named `…__VeriFast_copy` whose body is the
library's body, word for word (`verify.sh` checks the text against `original/`), with a contract on the bytes:
`req [?f](bytes as *u8)[..bytes.len()] |-> ?bs &*& slice_ptr_valid(…)` and the `ens` the table gives. The copies are NOT
checked against the library functions' safe types: VeriFast does not show that a caller holding only a `&[u8]` gets that
`req`, nor that the `&CStr` returned meets `<CStr>.share`. The obstacle is item 1 of "Not done". So these two proofs say what
the library's code does with the bytes; they do not say that the safe functions are sound.

## Trusted text (not proved)

Both items were approved 23 Dec 2026. They are quoted here VERBATIM.

1. **The std spec of `core::slice::memchr::memchr`** (approved 23 Dec 2026), in `bin/rust/std/lib.rsspec` of the pinned
   VeriFast (`mod slice { mod memchr {`; added by 46a6ebea):

   ```
           // core's memchr (library/core/src/slice/memchr.rs): the index of the FIRST byte equal to `x`, or None if no byte is.
           // TRUSTED. Its byte-by-byte path (memchr_naive) is proved against this contract in tests/rust/memchr_naive_body.rs;
           // the word-at-a-time path (memchr_aligned's run-time branch) is not: see that file.
           fn memchr<'a>(x: u8, text: &'a [u8]) -> std::option::Option<usize>;
           //@ req [?f](text as *u8)[..text.len()] |-> ?bs;
           /*@
           ens [f](text as *u8)[..text.len()] |-> bs &*&
               match result {
                   Option::None => !mem(x, bs),
                   Option::Some(i) => 0 <= i &*& i < text.len() &*& nth(i, bs) == x &*& !mem(x, take(i, bs))
               };
           @*/
           //@ on_unwind_ens false;
   ```

   It uses `mem`, a definition (no lemma about it is assumed) that 46a6ebea adds to `bin/rust/list.rsspec`:

   ```
   // A definition only (as in VeriFast's C list.gh): no lemma about it is assumed.
   fix mem<t>(x: t, xs: list<t>) -> bool {
       match xs {
           nil => false,
           cons(x0, xs0) => x0 == x || mem(x, xs0)
       }
   }
   ```

   What it says: the FIRST index holding `x`, or `None` if no byte holds it. Its byte-by-byte path (`memchr_naive`) is proved
   against it in that VeriFast's `tests/rust/memchr_naive_body.rs`; the word-at-a-time path is not (VeriFast gives a `usize`
   read from bytes only an opaque value, so `contains_zero_byte` cannot be linked to the bytes). build-verifast.sh pins the
   VeriFast tree, and with it this text.

2. **The contract of C's `strlen`** (approved 23 Dec 2026), `c_strlen__VeriFast_trusted` in `verified/ffi/c_str.rs`:

   ```
   unsafe fn c_strlen__VeriFast_trusted(s: *const c_char) -> usize
   //@ req [?f]s[..?n] |-> ?bs &*& is_cstr(bs) == true;
   //@ ens [f]s[..n] |-> bs &*& result == n - 1;
   //@ on_unwind_ens false;
   //@ assume_correct
   {
       unsafe extern "C" {
           /// Provided by libc or compiler_builtins.
           fn strlen(s: *const c_char) -> usize;
       }
       unsafe { strlen(s) }
   }
   ```

   with `is_cstr` (also in `verified/ffi/c_str.rs`):

   ```
   fix is_cstr(bs: list<u8>) -> bool {
       match bs {
           nil => false,
           cons(b, bs0) => if b == 0 { bs0 == nil } else { is_cstr(bs0) }
       }
   }
   ```

   C's `strlen` is extern "C", so VeriFast cannot check it, and a declaration in an `extern` block cannot carry a contract in
   this VeriFast. So the contract is on a Rust fn whose body is strlen's extern block and the call, marked `assume_correct`
   (its body is not verified). That needs `-allow_assume`, which would also let a ghost `assume` statement through, so
   `verify.sh` pins the whole text of this fn, and of `is_cstr`, by SHA-256, and checks that the lines with the word
   `assume` or `assume_correct` are exactly those of `expected-assume-lines.txt` (one `//@ assume_correct`, the comments, and
   the two `kani::assume` lines of the Kani harnesses, which are not compiled here).

   **The contract holds where `c_char` is `u8`**, as on this proof's target, aarch64-unknown-linux-gnu (`is_cstr` is over a
   `list<u8>`). Nothing is said for targets where `c_char` is `i8`; verify.sh takes no other target.

## The match-guard change (VeriFast 9da28454)

`from_bytes_with_nul` matches on `memchr`'s result with a guard: `Some(nul_pos) if nul_pos + 1 == bytes.len() => …`. rustc
compiles the guard so that `nul_pos` there is a reference to the payload of the matched `Option`, and VeriFast before 9da28454
refuses the address of an enum's payload. The change translates such a guard binding as a copy of the payload's value, read
where the guard reads it, and only when the translator itself shows that the copy is that value: every assignment to the
binding is a shared borrow of one place of a local; nothing else in the function borrows or points into that local; and on
every path from the borrow to a use of the binding nothing may write the borrowed place. In the guard the binding may only be
read; any other use (passing it on as a reference, a reborrow, a write) is an error. Otherwise the old translation, and its
error, stay. It adds no trusted text. It was tested in that VeriFast's `tests/rust/match_guard_*.rs`, with must-fail cases.

## How the code differs from the library's (`verified-differences.txt`)

- `#[lang = "CStr"]` and `#[rustc_diagnostic_item = "cstr_type"]` are removed: the crate is not core, and core has them.
- `Default for &CStr`: `c""` is a value of core's CStr, so the body makes one of this crate's. Not in scope.
- `strlen`: the body is the loop of its `if const` branch. The stand-in `const_eval_select!` runs only the `else` block, and
  that block (a call of C's `strlen`) cannot be compiled in a const fn without the real intrinsic.
- `as_ptr`, `count_bytes`, `is_empty`, `to_bytes_with_nul`: the elided lifetime of `&self` is named `'a` (the same type; a contract has to name it).
  In `as_ptr`, `count_bytes` and `is_empty` the result is also put in a local `r` that is then returned, so that ghost code can close the share after the last step.
- The opening `{` of some functions is on its own line, after the contract.
- Unsafe functions with the library's code: `to_bytes_with_nul__VeriFast_copy` and `to_bytes__VeriFast_copy` (to_bytes's
  copy calls the copy of to_bytes_with_nul), `from_bytes_with_nul_unchecked_compiletime__VeriFast_copy` (the `if const`
  branch of from_bytes_with_nul_unchecked), `from_bytes_until_nul__VeriFast_copy`, `from_bytes_with_nul__VeriFast_copy`,
  `strlen_runtime__VeriFast_copy` (strlen's `else` block, its call going to `c_strlen__VeriFast_trusted`) and
  `from_ptr_runtime__VeriFast_copy` (from_ptr's body, its call of `strlen` going to `strlen_runtime__VeriFast_copy`).
  `verify.sh` checks the bodies.
- `c_strlen__VeriFast_trusted` (trusted item 2): strlen's extern block and the call.
- `verified/lib.rs`, all of it (the `=== lib.rs` section): crate attributes, `mod` re-exports of core, and the stand-ins.

## Not done, and why

1. **`from_bytes_until_nul`, `from_bytes_with_nul` against their types**: only their verbatim copies are proved (above).
   The step from the bytes' shares to the CStr's needs no new rule either (the bytes are read with the borrow open
   strongly, and the fraction read is closed as a full borrow of the bytes with the invariant). What is left: memchr's contract asks for the bytes also when the slice is
   empty (an empty `&[u8]` need not point into an allocation); `from_bytes_with_nul_unchecked`'s contract keeps the ends of
   the new reference; and the borrow has to be closed after the call of `from_bytes_with_nul_unchecked`, which is the end of
   the `Ok` arm.
2. **strlen and from_ptr in place**: the stand-in `const_eval_select!` runs only the `else` block, and that block (a call of
   C's `strlen`) cannot be compiled in a const fn. So the run-time branch is proved on the non-const copies above, not in
   `strlen` itself.
3. **`to_bytes` against its type.** Its body calls `self.to_bytes_with_nul()`, which reborrows `self`; for a `&CStr` VeriFast
   asks then that `self` is set up for the lifetime (`[_]frac_borrow('a, ref_initialized_(self))`), which the type of a
   `&'a CStr` argument does not give. Until then its body is proved on the copy.

## Sharing the bytes one by one

`to_bytes_with_nul` returns the CStr's bytes as a `&'a [u8]`, whose share is a share of each byte with any value, while the
share of a CStr is a fractured borrow of its bytes with their invariant. No new rule of the lifetime logic is needed:
`cstr_bytes_forget` uses `frac_borrow_implies` with the bi-implication "the bytes with the invariant are half of them with the
invariant and half of them with any values" (back, the two halves are fractions of the same bytes, so their values agree), then
`frac_borrow_split` and `frac_borrow_implies_scaled` keep the half with any values; `bytes_any_share` splits that byte by byte.
The new slice is set up byte by byte from those shares (`init_slice_ref_shared`, with `init_ref_share_m::<u8>`). The lemmas
`frac_borrow_split`, `frac_borrow_sep` and `frac_borrow_implies_scaled` are VeriFast's, in its lifetime logic, where they are
marked as not in RustBelt.

A caller that holds a plain `&'a CStr` parameter cannot call `to_bytes_with_nul` in VeriFast yet: the implicit reborrow at the call needs `ref_initialized` for the CStr, which the type does not give.
