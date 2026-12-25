# Challenge 20: the char searchers of `core::str::pattern` (VeriFast)

`original/str/pattern.rs` is `library/core/src/str/pattern.rs` (main f94155ef) with eight adjusted lines (shown
below). `verified/str/pattern.rs` is the same file with VeriFast annotations. The refinement checker shows that
`verified/` refines `original/`. Challenge 21 is about the same library file; its proof is separate.

## Run

**This proof uses a changed VeriFast**: release 26.10 plus `verifast-26.10.patch`. To build it and check everything, on
Linux (x86_64) or macOS (arm64), in this folder:

```
bash build-verifast.sh ~/vf-ch20 && PATH=~/vf-ch20/bin:$PATH VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
```

Expected: no refinement errors; then 2663 statements for `verified/` with debug assertions on, and 2659 with them off; and, both
times, 1148 for the two copies ("Panics"). These are sums over separate runs, so shared source lines count more than once. `.github/workflows/verifast-challenge-20.yml` runs the same two scripts. The present
form has been run only on an arm64 Mac. There, `gcc` must be Apple's and `rustc` must be rustup's.

The proof is for aarch64 with a 64-bit `usize` and `-C target-feature=-neon`.

## What is proved

The type invariant `C` of each searcher is its `own` predicate:

- `CharSearcher`: the haystack is valid UTF-8; `finger <= finger_back <= haystack.len()`, both on char
  boundaries; `utf8_size` and `utf8_encoded` are the UTF-8 encoding of `needle`.
- `MultiCharEqSearcher`: the haystack is valid UTF-8; `char_indices` has a window of the haystack left, and both
  ends of it are in range and on char boundaries.
- `CharArraySearcher`, `CharArrayRefSearcher`, `CharSliceSearcher`, `CharPredicateSearcher`: `C` of the
  `MultiCharEqSearcher` inside.

1. **A new searcher satisfies `C`**: proved for the `into_searcher` of `char`, of `MultiCharEqPattern` and of the four
   wrappers (the last four in the copy `verified-unwind/`, see "Panics").
2. **and 3.** Each method below is proved to have no undefined behaviour when `C` holds, to keep `C` and the haystack, and to
   return only indices `a <= b <= haystack.len()` that both lie on char boundaries.

| | `CharSearcher` | `MultiCharEqSearcher` | the four wrappers |
|---|---|---|---|
| `next`, `next_back` | own body | own body | own body (macro) |
| `next_match`, `next_match_back` | own body | trait default | own body (macro) |
| `next_reject`, `next_reject_back` | trait default | trait default | own body (macro) |

"Trait default" is the default body in `Searcher` or `ReverseSearcher`, verified once for every `Self` that keeps
the trait's contract. The challenge calls the last method `next_back_reject`; in the library it is `next_reject_back`.

There is no bound on the length of the haystack, or on the number of chars in a pattern.

## Panics

Paths after a panic are checked too, as with `-C panic=unwind`. Integer overflow and the functions' own `debug_assert!`s count
as panics. Stack overflow, running out of memory and aborts do not.

| Function | Panics | State afterwards |
|---|---|---|
| `CharSearcher`: all six methods, and `utf8_size` | never | |
| `into_searcher` of `char`, `MultiCharEqPattern` and the four wrappers | never | |
| closure's `matches` | only if the closure does | the closure's state is some valid value, which may have changed |
| `next`, `next_back` of `MultiCharEqSearcher` and the four wrappers | only if `matches` does | `C` holds, same haystack; exactly the char that was being tested is gone from the end being searched |
| their other four methods | only if `matches` does | `C` holds, same haystack |
| `matches` of `[char; N]` | only if `<[char]>::contains` does (its contract allows it) | the array is a valid value |
| `matches` of `&[char]` | only if `<[char]>::contains` does (its contract allows it) | the reference is a valid value |
| `matches` of `&[char; N]` | only if `<[char]>::contains` does (its contract allows it) | the reference is a valid value |

- **Every function's paths after a panic are checked in `verified/`**, with no exception. The eight functions that call the
  user's pattern (`next` and `next_back` of `MultiCharEqSearcher`, and the wrappers' six methods, macro `searcher_methods!`) have
  ghost steps on the path where that call panics (`f(..) /*@ on_unwind { .. } @*/`), which show `C` again.
- **A second copy, `verified-unwind/`**, checks the same eight with their contracts after a panic written out field by field, and
  the `into_searcher` of the wrappers, with the search methods and `into_searcher` as `unsafe fn` (some written out for each type).
- **`matches` of `[char; N]`, of `&[char; N]` and of `&[char]` are proved in `verified-unwind/` only.** Each proof ends a lifetime on the path where
  `contains` panics, with an `on_unwind` block after the call. In `verified/` they have no contract and are skipped, as before; the
  code is the same in both copies. For `&[char]`, `*self` is a shared reference with a lifetime `'_0` that the impl does not name.
  Like every function, `matches` holds a token for its own lifetime, which lies inside `'_0` (the lifetimes in a function's argument
  types outlive the call); part of it is traded for part of `'_0`'s token. `contains` is called at the intersection of `'_0` and a
  fresh lifetime at which `c` is shared; the slice's share is moved to that shorter lifetime by a lemma proved here
  (`slice_ref_own_share_mono`, at the end of the file). On both paths after the call the fresh lifetime ends and the token is given
  back. The contract is the trait's, plus what holds after a panic; the trait's contract is unchanged, so no caller changes.
  `&[char; N]` is proved in the same way. Its share (the elements' shares and that the address is valid) is moved to the shorter
  lifetime twice, by `array_ref_own_share_mono`: one copy becomes the share of the slice of the N chars that `contains` is called
  on, and the other is used by the implicit reborrow of `*self`.
- The functions of `StrSearcher` and `TwoWaySearcher` that have a contract here are checked without that option too; what they
  promise is in the Challenge 21 proof.
- "Only if `matches` does" is checked on `verified-calm/`, which is `verified/` with `on_unwind_ens false` for every function of the
  char searchers: *if* `matches` does not panic, none of the others does.
- `verified-unwind/client.rs` uses any searcher again after a panic, or drops it. It models the panic; it does not catch it.
- The refinement checker does not compare what happens while unwinding. So `verify.sh` also compares the code without comments, as text.
  - `verified.expected-diff` (from `original/`): only code for `StrSearcher`. `TwoWaySearcher::next` and `next_back` and the functions of
    `TwoWayStrategy` are `unsafe fn`, their four calls in `StrSearcher` are in `unsafe` blocks, and one `while let` (in
    `maximal_suffix`) is written as `loop` with `let else`.
  - `verified-unwind.expected-diff` (from `verified/`): the `unsafe` keywords and blocks, and the functions written out. That these
    are what the macros give is by reading.
- Panic coverage of this proof first appeared in model-checking/verify-rust-std#848. The work here was done separately.

## What is not proved

- How far a search had got when a panic stopped it, for the methods other than `next` and `next_back`.
- Termination.
- That no match is missed, or that successive steps are adjacent. The challenge does not ask for this.
- The order of successive steps. Each step's contract says `a <= b <= len` on char boundaries, which is what the
  challenge asks for. It does not say that a forward step starts at or after the end of the one before, that a backward
  step ends at or before the start of the one before, or, for a `DoubleEndedSearcher`, that forward and backward steps
  do not cross. Some unsafe callers in std rely on that order: `split`, `rsplit`, `replace`, `trim_matches` and
  `String::remove_matches`. So this proof does not by itself make those callers safe.
- That the searcher made by `char::into_searcher` searches the haystack it was given: its contract does not say
  `result.haystack == haystack`. Callers such as `split_once(char)` slice the string they passed in.
- `haystack()`, the derived `Clone` and `Debug`, the hand-written `Debug` of `CharPredicateSearcher`, and the other
  methods of `Pattern`.
- The SIMD code (`simd_contains`, `small_slice_eq`), which is not compiled here.
- `StrSearcher`, which is Challenge 21. Its four own methods are skipped here, and VeriFast lists them by name. The default methods of
  the traits rely on the promise about char boundaries; for `StrSearcher`, only the Challenge 21 proof checks that promise.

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

These lines are in `next` and `next_back` of `CharSearcher` and `MultiCharEqSearcher`, so they are part of the code this
challenge is about. `as_str()` is `from_utf8_unchecked(self.iter.as_slice())`, so both forms give the number of bytes left, and
neither panics or drops anything. That is by reading, not machine-checked. `verify.sh` checks that nothing else differs from `library/`.

## Taken on trust

- **Contracts of library functions** (in VeriFast's `bin/rust`).
  - In the `slice` module, which the challenge lets us assume: `get`, `get_unchecked`, range indexing, `==` on
    `[u8]`, `memchr`/`memrchr` (only that a returned index is in range and holds the byte), and `contains` (only the
    contract of a safe function with two shared references: nothing about the result, and it may panic).
  - Beyond the challenge's own list: `next`, `next_back` and `as_str` of `Chars` and `CharIndices`, and `CharIndices::offset`;
    `str::get_unchecked`, `chars`, `char_indices`, `as_bytes`, `len`; `char::encode_utf8` and `len_utf8`; the conversions
    between `usize` and `u8`; `Result::expect`; `?` on `Option`; and the call of a closure (`FnMut::call_mut`), which may change
    the closure's state, also if it panics.
  - What these say about UTF-8 is kept to what the functions do. `encode_utf8` writes `char_utf8(c)`, which is std's encoder
    (`encode_utf8_raw_unchecked`) written out in VeriFast's library; `len_utf8` gives `char_len_utf8(c)`, std's `len_utf8`
    written out. `next` of `Chars` and `CharIndices` decodes the first char, whose bytes are those at the front; `next_back`
    the last one, whose bytes are those at the end. **Proved here, not assumed:** that `char_utf8(c)` is, for every `char`,
    valid UTF-8 that is one sequence of `char_len_utf8(c)` bytes, 1 to 4, whose first byte gives that length (lemma
    `char_utf8_facts`); and so that what `next` leaves starts at a char boundary, and that where `next_back` cuts is a char
    boundary with valid UTF-8 before it (lemma `char_back_valid`).
- **When these library functions panic.** Range indexing: only if the range is out of bounds. The closure, and `<[T]>::contains`
  (it calls `T::eq`): at any time. The others: never, when used as their contracts ask. The evidence is the library's own code (lines of `library/core/src`):

  | Function | Where |
  |---|---|
  | range indexing of `[u8; 4]` (in `CharSearcher::next_match` and `next_match_back`) | `array/mod.rs:389`, `slice/index.rs:405` |
  | `get`, `get_unchecked`, `==`, `memchr`, `memrchr` of slices | `slice/index.rs:335`; `slice/mod.rs:656`; `slice/cmp.rs:19`, `140`; `slice/memchr.rs:29`, `124` |
  | `Chars::next`, `next_back`, `as_str` | `str/iter.rs:43`, `129`, `160`; `str/validations.rs:37`, `80` |
  | `CharIndices::next`, `next_back`, `as_str`, `offset` | `str/iter.rs:186`, `219`, `238`, `274` |
  | `str::len`, `as_bytes`, `get_unchecked`, `chars`, `char_indices` | `str/mod.rs:155`, `515`, `701`, `1099`, `1156` |
  | `char::len_utf8`, `encode_utf8` | `char/methods.rs:667`, `736`, `2580` |
  | `u8` to `usize`, `usize` to `u8`; `Result::expect` on `Ok`; `?` on `Option` | `convert/num.rs:162`, `394`; `result.rs:1178`; `option.rs:2875`, `2889` |

- **Rules of VeriFast's library without a proof**: `frac_borrow_sep`, `frac_borrow_implies_scaled`, `open_frac_borrow_for_init_ref_lemma`,
  `close_frac_borrow_for_init_ref_lemma`, `reborrow_str_ref`, `reborrow_slice_ref`, `close_tuple_1_own`, `close_tuple_2_own`,
  `CharIndices_upcast`, the `upcast` lemmas for `usize`, `u8`, `char` and `[u8; N]`, `points_to_upcast` and
  `points_to_downcast`; and, as in every VeriFast proof for Rust, its basic rules for lifetimes, references, arrays and lists.
- **Three rules that this VeriFast adds**, without a proof:
  - *The owning of a shared reference, folded or unfolded.* Owning a `&'a T` is sharing its pointee for `'a`. A contract written by
    hand says this folded (`<&'a T>.own`), while the contract that VeriFast makes for a safe function says it unfolded (the share
    of the pointee at `'a`). When one form is needed and only the other is there, VeriFast now converts between them, taking the
    one step that ghost code (`open` or `close`) would take; only a duplicable part of the share is given. The `matches` of `&[char]`
    and of `&[char; N]` need this: as a safe trait method with a contract, each is checked against both forms.
  - *The implicit reborrow of an array behind a shared reference* (`reborrow_array_ref_implicit`). Where Rust passes on a `&[T; N]`
    with an implicit `&*r`, VeriFast now asks for the share of the array (its elements' shares and that its address is valid) and
    a token for the reference's lifetime, instead of a form that no rule makes from a share. Only for element types without
    interior mutability (`UnsafeCell`). The `matches` of `&[char; N]` uses it.
  - *What a safe function assumes of a `&[T; N]`.* The contract that VeriFast makes for a safe function writes the owning of a
    `&'a [T; N]` as the share of the array at `'a`, which includes that its address is valid (as for `&'a [T]`), and no longer
    as the elements' shares alone. Every caller of such a function must now show that the address is valid. This is what lets the
    `matches` of `&[char; N]` pass both of its checks.
- **Loops with a `req`/`ens` specification.** In this VeriFast such a loop cannot have an `on_unwind_ens` of its own, and a panic
  that leaves such a loop is not checked against a clause of the loop's own (that handling is not part of this VeriFast). None of the
  char searchers' loops has such a specification (they have invariants); the four in `TwoWaySearcher` (Challenge 21's code) do.
  This VeriFast includes the repairs to how such loops treat `old_x` (the value of x at the start of a pass), found after the
  first release of this proof: a loop's `old_x` is its own on every way out, every variable it assigns has one, and a loop whose
  body would assign one, or that has a non-ghost variable of that name in scope, is refused.
- **The contract of the unsafe traits `Searcher` and `ReverseSearcher`.** Their documentation promises char boundaries, and we
  state that promise as the methods' contract. Implementations in this file that have a contract are checked against it;
  implementations in other crates are trusted to keep it, as in Rust.
- **Two assumptions in the file that this challenge does not use**; both are for `StrSearcher`.
  - A3: one `assume(false)`, in the lemma `StrSearcherImpl_upcast_id`: casting a `StrSearcherImpl` to its own type changes nothing.
  - T1: one `assume_correct`, for the body of `TwoWaySearcher::byteset_create`. Its contract says only that it reads the bytes and
    leaves them as they are, also if it panics.
- **The `StrSearcher` code in this file** also uses library contracts that the char searchers do not: range indexing of `[T]`,
  `cmp::min` and `max`, `usize::wrapping_sub`, and iteration over `Range<usize>` and `Rev`. The Challenge 21 proof lists them.
- **VeriFast itself, with the patch.** It has known soundness bugs. We checked this proof, before the panic paths were added,
  against those known to us on 2026-12-07 and found none that it relies on.

## The checks in `verify.sh`

Each declaration of `verified/` has a VeriFast run of its own (`verify-panics.sh`). The scripts fail if:

- `-ignore_unwind_paths` (which skips the paths after a panic) is used anywhere;
- anything that a function promises after a panic differs from `panic-contracts.txt`;
- the number of verified statements differs (a function that loses its contract is skipped without a message), or a method of one of
  the six searchers is skipped, other than the hand-written `Debug::fmt` of `CharPredicateSearcher`;
- there is an `assume(` or an `assume_correct` besides A3 and T1;
- `verified/` differs from `original/`, `original/` from `library/`, or a copy from `verified/`, in more than is listed here.

VeriFast's other flags: `-skip_specless_fns` (functions without a contract are not verified), `-allow_assume` (for A3 and T1),
`-allow_dead_code` (VeriFast does not report code that it finds to be unreachable), `-focus` (checks one declaration).

## The changed VeriFast

Release 26.10 cannot check this file. The patch adds about 20,000 lines: support for `str`, associated types and contracts on
trait methods, contracts of library functions, and repairs. It has not been reviewed by VeriFast's maintainers.
**Whoever accepts this proof also relies on the patch.**

- `build-verifast.sh` fetches the commit of release 26.10 from VeriFast's own repository, applies the patch, and stops unless
  the result has the expected Git tree hash. The other downloads (the Rust toolchain, VeriFast's package of OCaml and Z3, and
  one code generator) are pinned by SHA-256 or by Git commit.
- The patched `src` and `bin` are those of commit `e4aae85b351d939d6228acce8b8bfa828829f168` of
  https://github.com/tonygair/verifast (branch `local-outlives-on-5573a2e3-2026-12-24`). Nothing is downloaded from there.
  That commit is `5573a2e3` (branch `fix/array-ref-own-ptr-valid-2026-12-18`) plus a soundness repair of the storage of
  locals: a local's memory ends at its StorageDead (the end of its block) and begins anew at its StorageLive, so no pointer
  or reference to it can be used after its block.

The idea of building a patched VeriFast inside a solution comes from model-checking/verify-rust-std#828. Once a release
has these changes, the proof can be called from `check-verifast-proofs.sh`, and the patch, the build script and the
workflow can go.
