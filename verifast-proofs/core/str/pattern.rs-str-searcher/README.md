# Challenge 21: `StrSearcher` in `core::str::pattern` (VeriFast)

`original/str/pattern.rs` is `library/core/src/str/pattern.rs` (main f94155ef) with eight adjusted lines (shown
below; none is in `StrSearcher`). `verified/str/pattern.rs` is the same file with VeriFast annotations. The
refinement checker shows that `verified/` refines `original/`. Challenge 20 is about the same library file; its proof
is separate.

## Run

**This proof uses a changed VeriFast**: release 26.10 plus `verifast-26.10.patch`. To build it and check everything, on
Linux (x86_64) or macOS (arm64), in this folder:

```
bash build-verifast.sh ~/vf-ch21 && PATH=~/vf-ch21/bin:$PATH VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
```

Expected: 0 errors, 2558 statements verified, no refinement errors. With `DEBUG_ASSERTIONS=off`, 2537 statements.

`.github/workflows/verifast-challenge-21.yml` runs the same two scripts. The present form has been run on an arm64 Mac and
on x86_64 Linux. On the Mac, `gcc` must be Apple's and `rustc` must be rustup's.

The proof is for aarch64 with a 64-bit `usize` and `-C target-feature=-neon`.

## What is proved

The type invariant `C` is the predicate `<StrSearcher>.own`. Haystack and needle are valid UTF-8, and:

- empty needle: `position` and `end` are in range and on char boundaries;
- one-byte needle: the same, and the byte is the needle and is ASCII;
- Two-Way: the same for `position` and `end`; the critical positions and the period are in range; in the
  short-period case, `period` is a period of the needle, the critical positions fit it, and the remembered prefix
  and suffix (`memory`, `memory_back`) do match the haystack, unless the window no longer fits in it.

1. **A new searcher satisfies `C`.** `StrSearcher::new` and `<&str as Pattern>::into_searcher` are verified, with
   `TwoWaySearcher::new`, `maximal_suffix`, `reverse_maximal_suffix` and `byteset_create` (no longer assumed: it
   lends half of the bytes to a local lifetime as shares, names `iter` and `fold` at it with a statement-scoped
   `let_lft`, gives the iterator its ownership with a mid-chain ghost step, and takes the bytes back after `fold` on
   both paths, with `on_unwind` on the panic path).
2. **and 3.** Each method below is proved to have no undefined behaviour when `C` holds, to keep `C` and the
   haystack, and to return only indices `a <= b <= haystack.len()` that both lie on char boundaries.

| Method | Verified body |
|---|---|
| `next`, `next_match`, `next_back`, `next_match_back` | `StrSearcher`'s own, with `TwoWaySearcher::next` and `next_back` |
| `next_reject`, `next_reject_back` | the default bodies in `Searcher` and `ReverseSearcher`, verified once for every `Self` that keeps the trait's contract |

The challenge calls the last method `next_back_reject`; in the library it is `next_reject_back`.

There is no bound on the length of the haystack or the needle.

## Panics

Paths after a panic are checked too, for every function with a contract, as with `-C panic=unwind`. Integer overflow and the
functions' own `debug_assert!`s count as panics. Stack overflow, running out of memory and aborts do not.

| Function | Panics | State afterwards |
|---|---|---|
| `StrSearcher`: `next`, `next_match`, `next_reject`, `next_back`, `next_match_back`, `next_reject_back` | never | |
| `StrSearcher::new`, `<&str as Pattern>::into_searcher` | only if `byteset_create` does | no searcher was made; all permissions are back |
| `TwoWaySearcher::next`, `next_back`, `byteset_contains`, `maximal_suffix`; the functions of `TwoWayStrategy` | never | |
| `TwoWaySearcher::new` | on an empty needle (by reading the code); `StrSearcher::new`, its only caller, never passes one. Otherwise only if `byteset_create` does | no searcher was made; permission to read the needle is back |
| `TwoWaySearcher::reverse_maximal_suffix` | only if `known_period` is 0 or not a period of the needle (its `debug_assert!`); its only caller passes a period | permission to read the needle is back |
| default bodies of `next_match`, `next_reject`, `next_match_back`, `next_reject_back`, for any searcher | only if the searcher's own `next` or `next_back` does | the searcher keeps its invariant and its haystack; all permissions are back |
| `TwoWaySearcher::byteset_create` | only if `fold` does: its contract allows it, though the closure cannot panic (by reading the code: the shift is by less than 64) | permission to read the bytes is back (proved, with `on_unwind`) |

- "Only if `byteset_create` does" was checked by assuming, in a trial copy, that it never panics: VeriFast then accepts that
  the constructors never panic for a needle that `StrSearcher::new` can pass.
- `client/after_panic.rs` uses any searcher again after a panic: it starts from the state that the traits' contract promises
  then, and calls all six methods. It models the panic; it does not catch it. The contract does not say how far the searcher had got.
- `client/library_bodies.rs` proves, from core's own code, the contracts of `str::floor_char_boundary`,
  `str::ceil_char_boundary` and `char::len_utf8` that VeriFast's library states (see "Taken on trust"). `verify.sh` adds it
  the same way.
- The refinement checker does not compare what happens while unwinding. So `verify.sh` also compares the text of `verified/`
  and `original/` without comments. The differences are in `text.diff`: `TwoWaySearcher::next` and `next_back` and the
  functions of `TwoWayStrategy` are `unsafe fn`; the four places in `StrSearcher` that call them are in `unsafe` blocks; and
  one `while let` (in `maximal_suffix`) is written as `loop` with `let else`. None of these, and none of the eight adjusted
  lines, changes what is dropped, or when.
- Panic coverage of this proof first appeared in model-checking/verify-rust-std#843. The work here was done separately.

## What is not proved

- That the constructors never panic: `fold`'s contract allows a panic, though the closure that `byteset_create` passes
  cannot panic.
- Termination.
- That no match is missed, or that successive steps are adjacent. The challenge does not ask for this.
- The order of successive steps. Each step's contract says `a <= b <= len` on char boundaries, which is what the
  challenge asks for. It does not say that a forward step starts at or after the end of the one before, that a backward
  step ends at or before the start of the one before, or, for a `DoubleEndedSearcher`, that forward and backward steps
  do not cross. Some unsafe callers in std rely on that order: `split`, `rsplit`, `replace`, `trim_matches` and
  `String::remove_matches`. So this proof does not by itself make those callers safe.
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

## Taken on trust

- (T1, the body of `TwoWaySearcher::byteset_create`, is no longer taken on trust: it is proved. Its contract now also
  asks for the thread token, which `fold` needs, and, for an empty slice, a non-null pointer; `TwoWaySearcher::new` passes
  the thread token on. It still says nothing about the result.)
- **What owning a `slice::Iter` means** (in the patched VeriFast's `bin/rust/std/lib.rsspec`): `<Iter<'a, T>>.own(t, it)`
  is defined as: the elements still to come are the rest of a slice that thread `t` shares for the iterator's own
  lifetime `'a`. VeriFast does not check std's code for `Iter`, so some meaning has to be given. From it,
  `iter_own_from_share` (a share of a slice gives an owned `Iter` over it) is proved, and so are `lend_iter_elems` and
  `return_iter_elems`, which unpatched VeriFast takes on trust.
- **A3**: the rule `upcast_refl<T>(x: T)` in `upcast_rule.rsspec`, loaded with `-extern_spec`. It says
  `upcast::<T, T>(x) == x`: casting a value to its own type changes nothing.
- **Contracts of library functions** (in VeriFast's `bin/rust`).
  - In the `slice` module, which the challenge lets us assume: `get`, `get_unchecked`, `len`, `is_empty`, range indexing, `==`
    on `[u8]`, and `memchr`/`memrchr` (only that a returned index is in range and holds the byte).
  - Beyond the challenge's own list: `next` and `next_back` of `Chars`; `chars`, `as_bytes`, `len`, `is_empty` and range
    indexing of `str`; `cmp::min` and `cmp::max`; `usize::wrapping_sub`; iteration over `Range<usize>` and
    `Rev<Range<usize>>` (`into_iter`, `next`, `rev`); and `hint::assert_unchecked`, which the proof of
    `str::floor_char_boundary` calls (its contract only asks the caller to prove the condition).
  - `str::ceil_char_boundary`, `str::floor_char_boundary` and `char::len_utf8` are no longer taken on trust: each is proved in
    `client/library_bodies.rs` from core's body, against the same wording of the contract (that of VeriFast's
    `bin/rust/std/lib.rsspec`). `verify.sh` checks that each body there is core's (`library/core/src`), and each contract the
    library's, line for line, VeriFast's annotations aside. `u8::is_utf8_char_boundary`, which they call, is proved there
    the same way.
- **When these library functions panic.** Range indexing: only if the range is out of bounds or, for a `str`, not on a char
  boundary. The others: never, when used as their contracts ask. The evidence is the library's own code
  (lines of `library/core/src`):

  | Function | Where |
  |---|---|
  | range indexing of `[T]`; of `str` | `slice/index.rs:405`, `502`, `543`; `str/traits.rs:455`, `526` |
  | `[T]::get`, `get_unchecked`; `==` on `[u8]` | `slice/index.rs:183`, `205`; `slice/cmp.rs:19`, `140` |
  | `len`, `is_empty` of `[T]` and `str`; `as_bytes`, `chars` | `slice/mod.rs:122`, `142`; `str/mod.rs:155`, `175`, `515`, `1099` |
  | `floor_char_boundary`, `ceil_char_boundary` | `str/mod.rs:426`, `483` (now proved: `client/library_bodies.rs`) |
  | `Chars::next`, `next_back`; `char::len_utf8` | `str/iter.rs:43`, `129`; `char/methods.rs:667` (`len_utf8` now proved: `client/library_bodies.rs`) |
  | `memchr`, `memrchr` | `slice/memchr.rs:27`, `129` |
  | `cmp::min`, `max`; `usize::wrapping_sub` | `cmp.rs:1653`, `1760`; `num/uint_macros.rs:2797` |
  | iteration over `Range<usize>` and `Rev` | `iter/range.rs:1136`, `1178`; `iter/adapters/rev.rs:52` |

- **Rules of VeriFast's library without a proof**: `frac_borrow_sep`, `open_frac_borrow_for_init_ref_lemma`,
  `close_frac_borrow_for_init_ref_lemma`, `reborrow_str_ref`, `reborrow_slice_ref` and `close_tuple_2_own`; and, as in every
  VeriFast proof for Rust, its basic rules for lifetimes, references, arrays and lists.
- **The contract of the unsafe traits `Searcher` and `ReverseSearcher`.** Their documentation promises char boundaries, and we
  state that promise as the methods' contract. Implementations in this file that have a contract are checked against it;
  implementations in other crates are trusted to keep it, as in Rust.
- **VeriFast itself, with the patch.** It has known soundness bugs. We checked this proof against those known to us on
  2026-12-07 and found none that it relies on.

## The checks in `verify.sh`

Besides VeriFast and the refinement checker, it fails if:

- paths after a panic are skipped, or anything that a function says about panics differs from `panic-contracts.txt`;
- the number of verified statements differs (a function that loses its contract is skipped without a message), or a method of
  `StrSearcher` is skipped;
- there is an `assume(`, an `assume_correct`, or a second rule in `upcast_rule.rsspec`;
- a body in `client/library_bodies.rs` is not core's, or a contract there is not the one in VeriFast's `lib.rsspec`;
- `verified/` differs from `original/`, or `original/` from `library/`, in more than is listed here.

VeriFast's flags: `-skip_specless_fns` (functions without a contract are not verified), `-allow_assume` (was for T1; kept, no proof step needs it now),
`-extern_spec` (loads A3), `-allow_dead_code` (VeriFast does not report code that it finds to be unreachable).

## The changed VeriFast

Release 26.10 cannot check this file. The patch adds about 16,600 lines: support for `str`, associated types and contracts on
trait methods, contracts of library functions, and repairs. It has not been reviewed by VeriFast's maintainers.
**Whoever accepts this proof also relies on the patch.** Of the patch, 914 added lines are in VeriFast's specification files
(`bin/`): the contracts and rules that are taken on trust. The rest is the tool's source (`src/`).

- `build-verifast.sh` fetches the commit of release 26.10 from VeriFast's own repository, applies the patch, and stops unless
  the result has the expected Git tree hash. The other downloads (the Rust toolchain, VeriFast's package of OCaml and Z3, and
  one code generator) are pinned by SHA-256 or by Git commit.
- The patched `src` and `bin` are those of commit `7052af15b0a032246ed1b96a26c98e3bb825f16a` of
  https://github.com/tonygair/verifast (branch `local-outlives-on-795c3f04-2026-12-24`). Nothing is downloaded from there.
  That commit is `795c3f04` (branch `ch21-oldx-2026-12-18`) plus a soundness repair of the storage of locals: a local's
  memory ends at its StorageDead (the end of its block) and begins anew at its StorageLive, so no pointer or reference
  to it can be used after its block. `795c3f04` is `bf0a80cd` (branch `ch21-minimal-2026-12-17`) plus a soundness repair
  of requires/ensures loops: a loop's `old_x` values no longer reach past the loop, and the loop body may not assign them.
- This patch is cut down, for this proof, from our VeriFast with the changes for all our challenges (commit 43650984, branch
  `ch21-byteset-2026-12-17`, a patch of about 27,800 lines). Taken out: features that this proof does not use (with their
  repairs), and contracts of library functions that it does not call (their text is release 26.10's again). Kept: every
  repair of a rule that any proof can use, and every repair of something this proof uses. The branch has one commit per
  part that was taken out. The statement count is 41 lower: those were proved lemmas in the specification files that went
  with their features.
- Used by the proof of `byteset_create` (new in the previous version of this patch): an integer or `bool`
  can be read through a shared reference from its share and a lifetime token (the open, read, close step that
  VeriFast's own lemmas do by hand); `//@ let_lft 'k = k;` may stand in front of a single statement; a ghost step may be
  attached to a value in the middle of a call chain (`/*@ |x| ... @*/`); and `/*@ on_unwind { ... } @*/` after a call
  runs checked ghost steps on the path where that call panics. Forms these can't handle safely are refused with an
  error. Also: `T::IS_ZST` and `T::LAYOUT` with paths after a panic, ownership of arrays `[T; N]`, and ghost commands in
  a verified closure.

The idea of building a patched VeriFast inside a solution comes from model-checking/verify-rust-std#828. Once a release
has these changes, the proof can be called from `check-verifast-proofs.sh`, and the patch, the build script and the
workflow can go.
