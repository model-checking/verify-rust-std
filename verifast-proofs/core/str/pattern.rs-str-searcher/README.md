# Challenge 21: `StrSearcher` in `core::str::pattern` (VeriFast)

`original/str/pattern.rs` is `library/core/src/str/pattern.rs` (main f94155ef) with eight adjusted lines (shown
below; none is in `StrSearcher`). `verified/str/pattern.rs` is the same file with VeriFast annotations. The
refinement checker shows that `verified/` refines `original/`. The folder name has a suffix because the same
library file is also the subject of Challenge 20, whose proof is separate.

## Run

Put the `bin` directory of the VeriFast named under "Dependencies" on the `PATH`, then `bash verify.sh`. The
proof is for aarch64 with a 64-bit `usize` and `-C target-feature=-neon`. On another host:
`VFTARGET=aarch64-unknown-linux-gnu bash verify.sh`, after `rustup target add aarch64-unknown-linux-gnu` for the
Rust toolchain that VeriFast uses. Expected: 0 errors, 2207 statements verified, no refinement errors.

## What is proved

The type invariant `C` is the predicate `<StrSearcher>.own`. Haystack and needle are valid UTF-8, and:

- empty needle: `position` and `end` are in range and on char boundaries;
- one-byte needle: the same, and the byte is the needle and is ASCII;
- Two-Way: the same for `position` and `end`; the critical positions and the period are in range; in the
  short-period case, `period` is a period of the needle, the critical positions fit it, and the remembered prefix
  and suffix (`memory`, `memory_back`) do match the haystack, unless the window no longer fits in it.

1. **A new searcher satisfies `C`.** `StrSearcher::new` is verified, with `TwoWaySearcher::new`, `maximal_suffix`
   and `reverse_maximal_suffix`. This includes the facts about the period and the critical factorization. The
   body of one helper, `byteset_create`, is assumed (T1 below).
2. **and 3.** Each method below is proved to have no undefined behaviour when `C` holds, to keep `C` and the
   haystack, and to return only indices `a <= b <= haystack.len()` that both lie on char boundaries.

| Method | Verified body |
|---|---|
| `next`, `next_match`, `next_back`, `next_match_back` | `StrSearcher`'s own, with `TwoWaySearcher::next` and `next_back` |
| `next_reject`, `next_reject_back` | the default bodies in `Searcher` and `ReverseSearcher`, verified once for every `Self` that keeps the trait's contract |

The challenge calls the last method `next_back_reject`; in the library it is `next_reject_back`.

There is no bound on the length of the haystack or the needle.

Apart from annotations, comments and line breaks, `verified/` differs from `original/` only in this:
`TwoWaySearcher::next` and `next_back` and the functions of the private trait `TwoWayStrategy` are `unsafe fn`, because
their contracts say more than their types do; the four places in `StrSearcher` that call `next` and `next_back` are in
`unsafe` blocks; and one `while let` (in `maximal_suffix`) is written as `loop` with `let else`. The refinement checker
accepts these changes.

## What is not proved

- `<&str as Pattern>::into_searcher`, which only calls `StrSearcher::new(haystack, self)`. It has no contract and
  is skipped.
- What happens while unwinding after a panic (`-ignore_unwind_paths`).
- Termination, and the absence of panics.
- That no match is missed, or that successive steps are adjacent. The challenge does not ask for this.
- `haystack()`, the derived `Clone` and `Debug`, and the other methods of `Pattern`.
- The SIMD code (`simd_contains`, `small_slice_eq`), which is not compiled here.
- The six char searchers, which are Challenge 20. Their 30 methods are skipped here, and VeriFast lists them by name.
  The default methods of the traits rely on the promise about char boundaries; for the char searchers, only the
  Challenge 20 proof checks that promise.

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

They are in `CharSearcher` and `MultiCharEqSearcher`, which `StrSearcher` does not use. `verify.sh` checks that
nothing else differs from `library/`.

## Assumptions

- **A3, the one `assume(false)`**: the lemma `StrSearcherImpl_upcast_id`. VeriFast asks for a proof that a
  `StrSearcher` stays valid when its lifetimes are shortened. The lemma says that this leaves the field of type
  `StrSearcherImpl`, an enum without lifetime or type parameters, unchanged.
- **T1, the one `assume_correct`**: the body of `TwoWaySearcher::byteset_create`,
  `bytes.iter().fold(0, |a, &b| (1 << (b & 0x3f)) | a)`, is not verified. Its contract says only that it reads the
  bytes and leaves them as they are. Nothing is assumed about the result. `StrSearcher::new` calls it.
  `verify.sh` checks that A3 and T1 are the only ones.
- **Specifications of library functions** (in VeriFast's `bin/rust`; the functions are not verified here).
  - In the `slice` module, which the challenge lets us assume: `get`, `get_unchecked`, range indexing, `==` on
    `[u8]`, and `memchr`/`memrchr` (only that a returned index is in range and holds the byte).
  - Beyond the challenge's own list of assumptions: `next` and `next_back` of `Chars` (`str/iter.rs`); `chars`,
    `as_bytes`, `len`, `is_empty`, `ceil_char_boundary`, `floor_char_boundary` and range indexing of `str`;
    `char::len_utf8`; `cmp::min` and `cmp::max`.
- **Lemmas of VeriFast's library without a proof** (T2 is the `init_ref` pair, T3 is `frac_borrow_sep`).
  `frac_borrow_sep`, `open_frac_borrow_for_init_ref_lemma` and
  `close_frac_borrow_for_init_ref_lemma` are marked "Not in RustBelt; TODO: check soundness!" in VeriFast. The first
  is used to get the bytes of a shared `&str` when a searcher is created; the other two are used for shared
  references to a `TwoWaySearcher`. We have an informal argument for them, and no
  machine-checked proof.
- **The contract of the unsafe traits `Searcher` and `ReverseSearcher`.** Their methods are safe functions, but the
  traits' documentation promises char boundaries. We state that promise as the methods' contract. Implementations
  in this file that have a contract are checked against it; implementations in other crates are trusted to keep
  it, as in Rust. The char searchers are in this file but are skipped here.
- **VeriFast itself.** The VeriFast version used here has known soundness bugs that are not yet fixed. We checked this
  proof against each one known to us on 2026-12-07, by re-running it with fixes where we had them and otherwise by
  inspection, and found none that it relies on. This does not rule out bugs not yet found.

## Flags

- `-skip_specless_fns`: functions without a contract are not verified. VeriFast lists the skipped methods of
  unsafe traits, and `verify.sh` fails if `StrSearcher` is among them.
- `-ignore_unwind_paths`: paths after a panic are not checked. VeriFast's help says this is sound only when
  compiling with `-C panic=abort`. The LinkedList and RawVec proofs use it too.
- `-allow_assume`: allows A3.
- `-allow_dead_code`: VeriFast does not report code that it finds to be unreachable.
- `-C target-feature=-neon`: leaves out `simd_contains` and `small_slice_eq`, which need the `safety` crate. The
  searcher does not call them.

## Dependencies

The proof needs changes to VeriFast that are not yet released: branch
`integration/pattern-unsafe-trait-promises` of https://github.com/tonygair/verifast, commit
`0ad87bab4b1d31c8cfb05fac6320c6971bbd284d`. To build it, follow that repository's `README.Linux.md` or
`README.MacOS.md`. The proof is therefore not yet called from `check-verifast-proofs.sh`.
