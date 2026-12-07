# Challenge 20: the char searchers of `core::str::pattern` (VeriFast)

`original/str/pattern.rs` is `library/core/src/str/pattern.rs` (main f94155ef) with eight adjusted lines (shown
below). `verified/str/pattern.rs` is the same file with VeriFast annotations. The refinement checker shows that
`verified/` refines `original/`. The folder name has a suffix because the same library file is also the subject
of Challenge 21, whose proof is separate.

## Run

Put the `bin` directory of the VeriFast named under "Dependencies" on the `PATH`, then `bash verify.sh`. The
proof is for aarch64 with a 64-bit `usize` and `-C target-feature=-neon`. On another host:
`VFTARGET=aarch64-unknown-linux-gnu bash verify.sh`, after `rustup target add aarch64-unknown-linux-gnu` for the
Rust toolchain that VeriFast uses. Expected: 0 errors, 2289 statements verified, no refinement errors. With debug
assertions off (`-C debug-assertions=off`), it passes as well, with 2285 statements; `verify.sh` does not run that.

## What is proved

The type invariant `C` of each searcher is its `own` predicate:

- `CharSearcher`: the haystack is valid UTF-8; `finger <= finger_back <= haystack.len()`, both on char
  boundaries; `utf8_size` and `utf8_encoded` are the UTF-8 encoding of `needle`.
- `MultiCharEqSearcher`: the haystack is valid UTF-8; `char_indices` has a window of the haystack left, and both
  ends of it are in range and on char boundaries.
- `CharArraySearcher`, `CharArrayRefSearcher`, `CharSliceSearcher`, `CharPredicateSearcher`: `C` of the
  `MultiCharEqSearcher` inside.

Each method below is proved to have no undefined behaviour when `C` holds, to keep `C` and the haystack, and to
return only indices `a <= b <= haystack.len()` that both lie on char boundaries.

| | `CharSearcher` | `MultiCharEqSearcher` | the four wrappers |
|---|---|---|---|
| `next` | own body | own body | own body (macro) |
| `next_match` | own body | trait default | own body (macro) |
| `next_reject` | trait default | trait default | own body (macro) |
| `next_back` | own body | own body | own body (macro) |
| `next_match_back` | own body | trait default | own body (macro) |
| `next_reject_back` | trait default | trait default | own body (macro) |

"Trait default" is the default body in `Searcher` or `ReverseSearcher`, verified once for every `Self` that keeps
the trait's contract. The challenge calls the last method `next_back_reject`; in the library it is
`next_reject_back`.

There is no bound on the length of the haystack, or on the number of chars in a pattern.

Apart from annotations, comments and line breaks, `verified/` differs from `original/` only in code for `StrSearcher`,
about which this proof makes no claim: `TwoWaySearcher::next` and `next_back` and the functions of the private trait
`TwoWayStrategy` are `unsafe fn`, the four places in `StrSearcher` that call `next` and `next_back` are in `unsafe`
blocks, and one `while let` (in `maximal_suffix`) is written as `loop` with `let else`. The refinement checker accepts
these changes.

**Criterion 1 (a new searcher satisfies `C`)** is proved for `<char as Pattern>::into_searcher` and
`MultiCharEqPattern::into_searcher`. For the four wrappers it is only partly machine-checked: see the next section.

## What is not proved

- **`into_searcher` of the four wrappers.** The macro `pattern_methods!` defines it as
  `($smap)(($pmap)(self).into_searcher(haystack))`. It has no contract and is skipped, because the macro is also
  used for `&&str`, whose searcher is of another kind. Proved are the inner `MultiCharEqPattern::into_searcher` and, for each
  wrapper, a lemma (`CharArraySearcher_create` and so on) that wrapping a searcher that satisfies `C` gives one
  that satisfies `C`. That the macro's one line does just this is by reading.
- **The four `MultiCharEq::matches` bodies** (closure, `[char; N]`, `&[char; N]`, `&[char]`). They have no
  contract of their own and are skipped. The searchers rely on the contract of the trait method, which says only
  that the pattern stays valid. The bodies are safe code: `(*self)(c)` and `self.contains(&c)`.
- What happens while unwinding after a panic (`-ignore_unwind_paths`).
- Termination, and the absence of panics.
- That no match is missed, or that successive steps are adjacent. The challenge does not ask for this.
- `haystack()`, the derived `Clone` and `Debug`, and the other methods of `Pattern`.
- The SIMD code (`simd_contains`, `small_slice_eq`), which is not compiled here.
- `StrSearcher`, which is Challenge 21. Its four methods (`next`, `next_match`, `next_back`, `next_match_back`) are
  skipped here, and VeriFast lists them by name. The default methods of the traits rely on the promise about char
  boundaries; for `StrSearcher`, only the Challenge 21 proof checks that promise.

## The eight adjusted lines

The file is compiled outside `core`, where the private field `iter` of `Chars` and `CharIndices` is not
accessible. Line numbers are those of the library file.

| Lines | Library | Here |
|---|---|---|
| 476, 543 | `let old_len = iter.iter.len();` | `let old_len = iter.as_str().len();` |
| 480 | `self.finger += old_len - iter.iter.len();` | `self.finger += old_len - iter.as_str().len();` |
| 547 | `self.finger_back -= old_len - iter.iter.len();` | `self.finger_back -= old_len - iter.as_str().len();` |
| 752, 772 | `let pre_len = s.iter.iter.len();` | `let pre_len = s.as_str().len();` |
| 754, 774 | `let len = s.iter.iter.len();` | `let len = s.as_str().len();` |

These lines are in `next` and `next_back` of `CharSearcher` and `MultiCharEqSearcher`, so they are part of the
code this challenge is about. `as_str()` is `from_utf8_unchecked(self.iter.as_slice())`, so both forms give the
number of bytes left. That argument is by reading, not machine-checked. `verify.sh` checks that nothing else
differs from `library/`.

## Assumptions

- **Specifications of library functions** (in VeriFast's `bin/rust`; the functions are not verified here).
  - In the `slice` module, which the challenge lets us assume: `get`, `get_unchecked`, range indexing, `==` on
    `[u8]`, and `memchr`/`memrchr` (only that a returned index is in range and holds the byte).
  - Beyond the challenge's own list of assumptions: `next`, `next_back` and `as_str` of `Chars` and `CharIndices`, and
    `CharIndices::offset` (`str/iter.rs`); `str::get_unchecked`, `chars`, `char_indices`, `as_bytes`, `len`;
    `char::encode_utf8` and `len_utf8`, including that the encoding is one UTF-8 sequence; the `usize` to `u8` and
    `u8` to `usize` conversions; `Result::expect`; the `?` operator on `Option`.
- **Lemmas of VeriFast's library without a proof.** Like every VeriFast proof for Rust, this one uses the basic rules
  for lifetimes, references, arrays and lists. Beyond those (T2 is the `init_ref` pair, T3 is `frac_borrow_sep`):
  - `frac_borrow_sep`, `open_frac_borrow_for_init_ref_lemma` and `close_frac_borrow_for_init_ref_lemma` are marked
    "Not in RustBelt; TODO: check soundness!" in VeriFast. The first is used to get the bytes of a shared `&str`
    when a searcher is created; the other two are used for shared references to a `CharSearcher`
    (`self.utf8_size()`). We have an informal argument for them, and no machine-checked proof.
  - Our VeriFast changes add these. `CharIndices_upcast` and the `upcast` lemmas for `usize`, `u8`, `char` and
    `[u8; N]`: changing a lifetime parameter does not change the value. `points_to_upcast` and `points_to_downcast`:
    memory that holds a value of a type also holds it as a value of a supertype, and back (used for a shared
    `CharSearcher`). `close_tuple_2_own`: a pair is owned if both of its parts are (used for `(usize, usize)`).
- **The contract of the unsafe traits `Searcher` and `ReverseSearcher`.** Their methods are safe functions, but the
  traits' documentation promises char boundaries. We state that promise as the methods' contract. Implementations
  in this file that have a contract are checked against it; implementations in other crates are trusted to keep
  it, as in Rust. `StrSearcher` is in this file but is skipped here.
- **Two assumptions in the file that this challenge does not use.** `verified/str/pattern.rs` has one `assume(false)`
  (A3, the lemma `StrSearcherImpl_upcast_id`: the upcast of `StrSearcherImpl`, which has no parameters, to itself is
  the identity) and one `assume_correct` (T1, the body of `TwoWaySearcher::byteset_create`). Both belong to `StrSearcher`.
  `verify.sh` checks that there are no others.
- **VeriFast itself.** The VeriFast version used here has known soundness bugs. We checked this proof against each one
  known to us on 2026-12-07 and found none that it relies on. This does not rule out bugs not yet found.
  - One is repaired in a later version of ours, and the proof passes there unchanged.
  - One bug is that the contracts of some `str`, slice and iterator functions do not ask that the memory is still there.
    The proof has not been changed for this. A test copy passes with stricter contracts for most of the functions that
    it calls, but not for the two that read from the four-byte array in `CharSearcher` (`get_unchecked` with an index,
    and indexing with a range). The copy is not a proof of the original code, and it fails the refinement check: it
    calls a helper function in place of `as_bytes`, and in the part that belongs to `StrSearcher` it loops forever where
    the original would panic.
  - The rest we checked by inspection, also of the MIR. Most need something that this code does not have: raw pointers,
    `UnsafeCell`, transmutes, function pointers, statics. Some let a proof use a reference whose memory is gone, and
    have no finished repair yet. The code has no raw pointers, and the only unsafe library functions that the verified
    functions call are `get_unchecked` on slices and on `str`, so the compiler's borrow checker excludes such references
    here.
  - An earlier version of this README named commit `0ad87bab`. That version did not check that the length of an array in
    ghost code is not negative, and the six functions of `CharArraySearcher` use such a step. The version named below
    checks it.

## Flags

- `-skip_specless_fns`: functions without a contract are not verified. VeriFast lists the skipped methods of
  unsafe traits, and `verify.sh` fails if one of the six searchers is among them.
- `-ignore_unwind_paths`: paths after a panic are not checked. VeriFast's help says this is sound only when
  compiling with `-C panic=abort`. The LinkedList and RawVec proofs use it too.
- `-allow_assume`: allows the `assume(false)` above.
- `-allow_dead_code`: VeriFast does not report code that it finds to be unreachable.
- `-C target-feature=-neon`: leaves out `simd_contains` and `small_slice_eq`, which need the `safety` crate. The
  searchers do not call them.

## Dependencies

The proof needs changes to VeriFast that are not yet released: branch
`integration/pattern-unsafe-trait-promises` of https://github.com/tonygair/verifast, commit
`bce5ba5c5319dce2664406b6dce8f31c27fbe6c2`. To build it, follow that repository's `README.Linux.md` or
`README.MacOS.md`. We ran `verify.sh` with this commit on Linux (arm64), and with slightly older commits of the same
branch on macOS (arm64, `a5bf94d8`) and on Linux (x86_64, with `VFTARGET` as above, `64800786`). The proof is not yet
called from `check-verifast-proofs.sh`.
