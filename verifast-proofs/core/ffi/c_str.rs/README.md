# Challenge 13 (CStr): first functions, with VeriFast

`original/ffi/c_str.rs` is `library/core/src/ffi/c_str.rs`, unchanged. `verified/` is a crate with a copy of it, with contracts
and proofs. `verified/lib.rs` is scaffolding: it supplies the `crate::` items that c_str.rs uses (stand-ins for the
core-private `const_eval_select!`, `UsizeNoHighBitMinusOne`, `ByteStr` and `ub_checks`). `verify.sh` runs everything;
`../c_str.rs-negative/verify.sh` runs the negative tests.

VeriFast: the public branch `merged-oldx-2026-12-18` (commit cfc70522b68a5155a90811ee84c145078d2c7eb1) of
github.com/tonygair/verifast, with its Rust toolchain nightly-2026-09-25 first on the PATH. Target aarch64-unknown-linux-gnu
(c_char is u8 there). No trusted text is added: no `assume`, no new trusted specs, no `-allow_assume`.

## What is proved (no bound on the length)

The invariant of the challenge is `is_cstr(bs)` (ghost, in `verified/ffi/c_str.rs`): the bytes end with a nul and have no other
nul. `cstr_bytes(l, bs)`: the bytes of the CStr at `l` are `bs`, readable, and `is_cstr(bs)`.

| Function | Contract (shortened) |
|---|---|
| `strlen` (the loop) | given the bytes up to and including the first nul, at most isize::MAX of them: returns their number minus 1; reads nothing else |
| `as_ptr` | given `[_]cstr_bytes(self, bs)`: the result has the address of the bytes, and can read them |
| `count_bytes` | `result == length(bs) - 1` |
| `is_empty` | `result == (length(bs) == 1)` |
| `to_bytes_with_nul` | the result is a slice of `bs`, of length `length(bs)`, valid, and `is_cstr(bs)` |

All with the paths after a panic (none of them may panic), debug assertions on and off, 237 statements.

## How the code differs from the library's (`verified-differences.txt`; `verify.sh` checks it)

- `#[lang = "CStr"]` and `#[rustc_diagnostic_item = "cstr_type"]` are removed: the crate is not core, and core has them already.
- `Default for &CStr`: `c""` is a value of core's CStr, so the body makes one of this crate's. Not in scope.
- `strlen`: the body is the loop of its `if const` branch. The run-time branch calls C's `strlen`; that would need a trusted
  contract for it (see "Not done").
- Four unsafe methods `*__VeriFast_copy` with the bodies of `as_ptr`, `count_bytes`, `is_empty` and `to_bytes_with_nul`
  (`verify.sh` checks that the bodies are the library's). The contracts are on these copies, not on the safe methods: VeriFast
  checks a contract of a safe method against its type, and it has no model of a place of type CStr (see "Not done", 1).

## Not done, and why

1. **Tool: unsized struct places.** `CStr` is a struct whose last field is unsized (`[c_char]`). VeriFast models a place of
   such a field as one points-to chunk with an opaque slice value, with no link to the bytes, and `<CStr>.own` takes such a
   value. So `<CStr>.share` cannot be defined from the bytes and proved (`CStr_share_full` cannot get the bytes from the full
   borrow), and the safe methods cannot be checked against their types. Needed: a model of a place of a struct with an
   unsized slice tail as the array of its elements (and `<S>.own`/full borrow content on the list of elements).
2. **Tool: `ref_initialized` for an unsized struct.** `from_bytes_with_nul_unchecked` makes `&*(bytes as *const [u8] as
   *const CStr)`, which needs `ref_initialized::<CStr>` of the new reference. `close_ref_initialized_CStr` asks for
   `ref_initialized::<[c_char]>` of the field, and nothing gives that from `slice_ref_initialized` of the bytes. Needed: a
   rule from `slice_ref_initialized::<T>(p, n)` to `ref_initialized::<[T]>` of the slice pointer. Blocks it, and so `from_ptr`,
   `from_bytes_until_nul`, `from_bytes_with_nul` and `Index<RangeFrom>`.
3. **Tool: `reborrow_ref_implicit` asks for a sized type.** `to_bytes` calls `self.to_bytes_with_nul()`; VeriFast refuses:
   "Type argument ffi::c_str::CStr for type parameter T must implement trait Sized". Needed: `T: ?Sized` on
   `reborrow_ref_implicit` (rust_belt/aliasing.rsspec).
4. **Trusted text: `memchr`.** Its spec says only that a found index holds the byte. `from_bytes_until_nul` and
   `from_bytes_with_nul` need the first one, and `None` only without one.
5. **Trusted text: C's `strlen`**, for the run-time branch of `strlen`.
