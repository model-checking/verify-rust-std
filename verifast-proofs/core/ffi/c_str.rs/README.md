# Challenge 13 (CStr): a partial proof with VeriFast

`original/ffi/c_str.rs` is `library/core/src/ffi/c_str.rs`, unchanged. `verified/` is a crate with a copy of it, with contracts
and proofs. `verified/lib.rs` is scaffolding: it supplies the `crate::` items that c_str.rs uses (stand-ins for the
core-private `const_eval_select!`, `UsizeNoHighBitMinusOne`, `ByteStr` and `ub_checks`).

- `build-verifast.sh DIR` builds the VeriFast this proof needs: commit acb3ca13123ee7bc4ddcf55b642376df43261c3f of
  github.com/tonygair/verifast (branch `unsized-tail-2026-12-23`), with its Rust toolchain nightly-2026-09-25. That commit
  adds to VeriFast a model of a struct whose last field is a slice, such as CStr. VeriFast without it (cfc70522, its parent
  branch) refuses this proof.
- `verify.sh` checks that `original/` is the library's file, that the code of `verified/` differs from it only as
  `verified-differences.txt` says, and runs VeriFast with debug assertions on (435 statements) and off (428).
- `../c_str.rs-negative/verify.sh`: 20 mutants, a false postcondition and at least one code bug for each proved function, all
  refused.
- `.github/workflows/verifast-challenge-13.yml` runs the three.

Target aarch64-unknown-linux-gnu (c_char is u8 there). Options `-skip_specless_fns -allow_dead_code`. The proof adds no
trusted text: no `assume`, no trusted specs or axioms. The trusted parts are those of the VeriFast commit above.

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
| `to_bytes_with_nul` | safe | its body proved on an unsafe copy, with a contract on the bytes; not against its type |
| `to_bytes` | safe | the same |
| `from_bytes_until_nul`, `from_bytes_with_nul` | safe | not done: need a `memchr` spec (trusted text, not approved) |
| `bytes`, `to_str`, `Index<RangeFrom>`, `CloneToUninit` | | not done |

No bound on the length anywhere. Every function is verified with the paths after a panic (none of them may panic).

`from_ptr`, as verified here, joins `strlen`'s compile-time loop to the run-time branch of `from_bytes_with_nul_unchecked`, so
neither real execution (all at compile time, or all at run time) is proved end to end: at run time `strlen` calls C's `strlen`,
which is not proved.

## How the code differs from the library's (`verified-differences.txt`)

- `#[lang = "CStr"]` and `#[rustc_diagnostic_item = "cstr_type"]` are removed: the crate is not core, and core has them.
- `Default for &CStr`: `c""` is a value of core's CStr, so the body makes one of this crate's. Not in scope.
- `strlen`: the body is the loop of its `if const` branch. The stand-in `const_eval_select!` runs only the `else` block, and
  that block (a call of C's `strlen`) cannot be compiled in a const fn without the real intrinsic.
- `as_ptr`, `count_bytes`, `is_empty`: the elided lifetime of `&self` is named `'a` (the same type; a contract has to name it),
  and the result is put in a local `r` that is then returned, so that ghost code can close the share after the last step.
- The opening `{` of some functions is on its own line, after the contract.
- Three unsafe functions with the library's code: `to_bytes_with_nul__VeriFast_copy` and `to_bytes__VeriFast_copy` (to_bytes's
  copy calls the copy of to_bytes_with_nul), and `from_bytes_with_nul_unchecked_compiletime__VeriFast_copy`, the `if const`
  branch of from_bytes_with_nul_unchecked. `verify.sh` checks the bodies.

## Not done, and why

1. **`from_bytes_until_nul`, `from_bytes_with_nul`** need trusted text that is not approved: a `memchr` spec that says the index
   is the *first* `x`, and `None` only without one. Now it says only that a found index holds `x`. The text needed:

   ```
   ens [f](text as *u8)[..text.len()] |-> bs &*&
       match result {
           Option::None => !mem(x, bs),
           Option::Some(i) => i < text.len() &*& nth(i, bs) == x &*& !mem(x, take(i, bs))
       };
   ```
2. **The run-time branch of `strlen`** (so of `from_ptr` at run time) calls C's `strlen`. It needs a trusted contract for it,
   not approved:

   ```
   unsafe fn strlen(s: *const c_char) -> usize;
   //@ req [?f]s[..?n] |-> ?bs &*& is_cstr(bs) == true &*& n <= isize::MAX;
   //@ ens [f]s[..n] |-> bs &*& result == n - 1;
   ```
   and a stand-in `const_eval_select!` that keeps both branches.
3. **`to_bytes_with_nul`, `to_bytes` against their types.** Their result, a `&[u8]`, has to be shared per byte with any value
   (`<[u8]>.share`), and the share of a CStr fixes the values (it needs them for the invariant). The lifetime logic turns one
   fractured borrow into another only both ways, so the per-byte shares can't be had from it. Needed: a borrow rule (a share
   that carries both views, or a one-way weakening of a fractured borrow of points-to values). Until then their bodies are
   proved on the copies.
