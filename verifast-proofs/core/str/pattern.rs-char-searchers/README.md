# Challenge 20: the char searchers of `core::str::pattern` (VeriFast)

`original/str/pattern.rs` is `library/core/src/str/pattern.rs` (main f94155ef) with eight adjusted lines (shown
below). `verified/str/pattern.rs` is the same file with VeriFast annotations. The refinement checker shows that
`verified/` refines `original/`. The folder name has a suffix because the same library file is also the subject
of Challenge 21, whose proof is separate.

## Run

**This proof uses a changed VeriFast**: release 26.10 plus `verifast-26.10.patch` (see "The changed VeriFast"). To
build it and check everything, on Linux (x86_64) or macOS (arm64), in this folder:

```
bash build-verifast.sh ~/vf-ch20 && PATH=~/vf-ch20/bin:$PATH VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
```

Expected: 0 errors, 2407 statements verified, no refinement errors; then 45 checks on panic paths ("Panics"), once with
debug assertions on and once with them off. `.github/workflows/verifast-challenge-20.yml` runs the same two scripts. On a
Mac, `gcc` must be Apple's: the build fails if a GNU `gcc` comes first on the PATH.

The proof is for aarch64 with a 64-bit `usize` and `-C target-feature=-neon`. `verify.sh` runs VeriFast over the whole file,
and the refinement checker, with debug assertions on. With `-C debug-assertions=off` added, both pass as well (2403
statements); CI does not run that.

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

**Criterion 1 (a new searcher satisfies `C`)** is proved for `<char as Pattern>::into_searcher`,
`MultiCharEqPattern::into_searcher` and the `into_searcher` of the four wrappers. Those four are proved in the copy
`verified-unwind/`, where `into_searcher` is an `unsafe fn` (see "Why there are copies"); in `verified/` they have no contract.

## Panics

The run over the whole file ignores what happens after a panic (`-ignore_unwind_paths`). `verify-panics.sh` then checks the
functions below one by one without that option, with `-C panic=unwind` and overflow checks on.

**Functions that have a contract but are checked only with `-ignore_unwind_paths`:** `CharSearcher::next_match` and
`CharSearcher::next_match_back`; and, for Challenge 21, `StrSearcher::new`, `TwoWaySearcher`'s `new`, `next`, `next_back`,
`byteset_create` (its body is assumed), `byteset_contains`, `maximal_suffix` and `reverse_maximal_suffix`, and `use_early_reject`,
`rejecting` and `matching` of `MatchOnly` and `RejectAndMatch`.

Unwind checking of the searchers of this file was first published in model-checking/verify-rust-std#843 (Challenge 21) and
#848 (Challenge 20). Ours was done separately, on a newer VeriFast.

"Never panics" is the contract `on_unwind_ens false`. Not counted are stack overflow, running out of memory, and aborts.

| Function | Panics? | After a panic |
|---|---|---|
| `CharSearcher`: `next`, `next_back`, `utf8_size`; `into_searcher` of `char`, `MultiCharEqPattern` and the four wrappers | never | - |
| `CharSearcher`: `next_match`, `next_match_back` | **not proved** (see below) | **not proved** |
| `CharSearcher`: `next_reject`, `next_reject_back` (trait defaults) | only if its `next` or `next_back` does, and they never do | - |
| closure's `matches` | if the closure does | the closure's state is some valid value, which may have changed |
| `MultiCharEqSearcher`: `next`, `next_back`; the same two of the four wrappers | only if `matches` does | `C` holds, same haystack, and exactly the char that was being tested is gone from the end being searched; the other end is unchanged |
| `MultiCharEqSearcher`: the four trait defaults; `next_match`, `next_reject`, `next_match_back`, `next_reject_back` of the four wrappers | only if `matches` does | `C` holds, same haystack |
| `matches` of `[char; N]`, `&[char; N]`, `&[char]` | not proved: they have no contract (see "What is not proved") | not proved |

- **No undefined behaviour while unwinding, and the searcher is safe to use afterwards.** `C` is the searcher's `own`
  predicate, so after a panic the caller has all that it had before. `verified-unwind/client.rs` shows what that is good
  for: for any searcher, it is searched again, or dropped. VeriFast has no specification of `catch_unwind`, so the catch is
  modelled: the precondition of `again` and `drop_it` is what `first` promises when it unwinds.
- **How far the search got.** For `next` and `next_back` the contract is exact. The result for the one char whose test
  panicked is lost. For the other methods the contract says only that `C` and the haystack are kept. It does not say
  that the ends only moved inwards, or which `Reject` (or `Match`, for `next_reject`) steps were passed over before the panic.
- **Only the user's code can panic.** VeriFast has no way to say where a panic comes from. The nearest statement is checked
  on `verified-calm/`, which is `verified/` with every `on_unwind_ens` changed to `false`: *if* `matches` does not panic,
  then no method of `MultiCharEqSearcher` or the wrappers does.
- **`CharSearcher::next_match` and `next_match_back` are not covered.** They compare with
  `&self.utf8_encoded[0..self.utf8_size()]`. The range is always in bounds, so this does not panic, but VeriFast's specification of
  indexing a `[u8; 4]` does not say that a range in bounds does not panic. Nor can we promise `C` after a panic there: at that
  point `finger` may be inside a char. So both have no `on_unwind_ens`, and are checked only in the run that ignores panics.

**Why there are copies.** VeriFast also checks a safe function against a contract that it generates from its type, and takes no
proof steps for that check. A function that calls user code cannot pass it: after the panic, `own` of the searcher has to
be put together again, and no ghost code runs then. An `unsafe fn` has no generated contract, only the trait's,
and for that one it takes proof steps. So in `verified-unwind/` the search methods of `Searcher` and `ReverseSearcher` are `unsafe fn`. Their
contracts and bodies are those of `verified/`, except that after a panic the contract lists the parts of `C`, and the
proof of the trait's contract puts them together. In `verified/`, the unwind contracts of these functions are therefore only
stated, not checked. `into_searcher` of `Pattern` is an `unsafe fn` in this copy too. The wrappers' never panics, but
VeriFast cannot generate the contract of a safe function that takes a `[char; N]`, and a trait's method is `unsafe` in all
implementations or in none. Their contracts ask for what a caller of the
safe function has (ownership of the pattern and a shared `haystack`), and promise `C`.

**Library functions taken not to panic.** VeriFast's specifications say so, and we compared each with the library's source
(`library/core/src`). Where a function can panic, the specification asks for what prevents it.

| Function | Evidence |
|---|---|
| `Chars::next`, `next_back` | `str/iter.rs` 43, 129 and `str/validations.rs` 37, 80: shifts and masks, `unwrap_unchecked`; valid UTF-8 is asked for |
| `CharIndices::next`, `next_back`, `offset` | `str/iter.rs` 186, 219, 274: the sums are at most the length of the haystack |
| `as_str` of both | `str/iter.rs` 160, 238: a conversion |
| `str::len`, `as_bytes`, `chars`, `char_indices` | `str/mod.rs` 155, 515, 1099, 1156: conversions and struct literals |
| `get_unchecked` of `str` and slices | `str/mod.rs` 701, `slice/mod.rs` 656: in bounds is asked for. Out of bounds would be undefined behaviour, not a panic |
| slice `get` with a range | `slice/index.rs` 335: `checked_sub` and a comparison, otherwise `None` |
| `==` on `[u8]` | `slice/cmp.rs` 19, 140: lengths, then `compare_bytes` |
| `memchr`, `memrchr` | `slice/memchr.rs` 29, 124: all indices and slices are within `text`, and `len - 2 * USIZE_BYTES` is reached only for longer texts |
| `char::encode_utf8` | `char/methods.rs` 736, 2580: panics if the buffer is too short; at least the char's length is asked for |
| `u8` to `usize`, `usize` to `u8` | `convert/num.rs` 162, 394, through `convert/mod.rs` 779, 805: a cast; `Err` if it does not fit |
| `Result::expect` | `result.rs` 1178: panics on `Err` only; only `Ok` has "does not panic" |
| `?` on `Option` | `option.rs` 2875, 2889: a `match` |

**Are the contracts empty promises?** For each function checked without `-ignore_unwind_paths` that has a body, we added `false`
to what it promises on return, and, where it may unwind, to what it promises then. VeriFast refused all of them, so both exits
are reached. It also refused seven planted faults on unwind paths, for the reason intended: the haystack field emptied while `matches` runs;
a wrong claim about which char is gone; the closure's permission lost; the searcher's `own` lost; a
claim that a closure that panicked is unchanged; a searcher that is still owned after its drop panicked; and a wrapper's
`into_searcher` that never panics while the one that it calls may.

## The code is the library's

The refinement checker ignores unwinding. A change in what is dropped, or when, if a call panics would not be a refinement
error. So `verify.sh` also takes the comments out (`strip-ghost.sh`) and compares the code as text. Every line that
differs is in one of two lists:

- `verified.expected-diff`, between `original/` and `verified/`: only the changes for `StrSearcher` listed under "What is
  proved". The `unsafe` blocks and keywords generate no code. The `let else` in `maximal_suffix` holds an `Option<&u8>`, as the
  `while let` did, and that has nothing to drop.
- `verified-unwind.expected-diff`, between `verified/` and `verified-unwind/`: `unsafe` on the search methods, `unsafe` blocks
  around their calls, and the wrappers' `next` and `next_back` written out for each type instead of once in the macro
  `searcher_methods!`, because their contracts name the type. Each body is still `self.0.next()` or `self.0.next_back()`.
  Also `unsafe` on `into_searcher`, which is written out for the five types that take it from the macro `pattern_methods!`. The macro's
  body is `($smap)(($pmap)(self).into_searcher(haystack))`. Written out is what that gives for each type, for example
  `CharSliceSearcher(MultiCharEqPattern(self).into_searcher(haystack))`. That this is the same is by reading the list.

The closure's `matches`, and the bodies of `next` and `next_back` of `MultiCharEqSearcher`, are the same text in all copies. Against the library,
the only difference is the eight lines below. These replace `iter.iter.len()` by `iter.as_str().len()`: no value with a
destructor is made or moved, and neither form panics.

## What is not proved

- **Panic paths of `CharSearcher::next_match` and `next_match_back`**, and what the other search methods but `next` and
  `next_back` say about how far they got before a panic. See "Panics". The panic paths of the `StrSearcher` and `TwoWaySearcher`
  functions in this file are not checked here; they belong to Challenge 21.
- **Three of the four `MultiCharEq::matches` bodies** (`[char; N]`, `&[char; N]`, `&[char]`). They have no
  contract of their own and are skipped. The searchers rely on the contract of the trait method, which says only
  that the pattern stays valid. The bodies are safe code: `self.contains(&c)`. VeriFast has no specification of
  `<[char]>::contains`, and for these `Self` types it cannot generate the contract that an explicit contract on a
  safe function has to follow from (an `&mut [char; N]` crashes the generator; for the two reference types it states
  the ownership of the pointee in another form than the trait's contract). For the two array types VeriFast also refuses
  the coercion from `&[char; N]` to `&[char]` in this call, because `N` is a parameter. The fourth body, the closure's `(*self)(c)`,
  is proved: its contract is the trait's. `FnMut::call_mut` may change the closure's state (the new owned value
  `v1` is any one), also if it panics. It uses `close_tuple_1_own`, a lemma of
  VeriFast's library without a proof, like `close_tuple_2_own` below.
- Termination.
- That no match is missed, or that successive steps are adjacent. The challenge does not ask for this.
- `haystack()`, the derived `Clone` and `Debug`, the hand-written `Debug` of `CharPredicateSearcher`, and the other
  methods of `Pattern`.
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
  - `reborrow_slice_ref` and `reborrow_str_ref` (in `aliasing.rsspec`) have the precondition `true`, marked "TODO" in VeriFast: they do
    not ask that the memory behind the reference is still there. They promise only that the new reference equals the old one, and
    give no permission to read. They are not named in our files: VeriFast inserts them where the compiler makes a shared
    `&str` or slice from another one. In this challenge's code that is, for `str`, in `next`, `next_match`, `next_back` and
    `next_match_back` of `CharSearcher`, in `next` and `next_back` of `MultiCharEqSearcher`, and in `into_searcher` of `char`,
    `MultiCharEqPattern` and the four wrappers; for slices, in `next_match` and `next_match_back` of `CharSearcher`. The `StrSearcher` code uses both too.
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
  `verify.sh` checks that there are no others, also in the two copies for the panic paths, which have the same two.
- **VeriFast itself.** The VeriFast version used here has known soundness bugs. Before we added the panic paths, we checked this proof against each one
  known to us on 2026-12-07 and found none that it relies on. This does not rule out bugs not yet found.
  - Many of them are repaired in this version.
  - Older versions had a bug where the contracts of some `str` and slice functions did not ask that the memory is still
    there. This version repairs it, and the proof was changed for it: indexing a `str` or a slice, and `get` and
    `get_unchecked` with an index, now need permission to read the memory. The lemmas `array_open_elem` and
    `array_close_elem` (and their `bytes_` forms) lend that permission for the call and take it back. The code is
    unchanged.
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
  unsafe traits, and `verify.sh` fails if one of the six searchers is among them, except the hand-written `Debug::fmt`
  of `CharPredicateSearcher`, which this version lists and which is not part of the challenge. It also fails unless
  exactly 2407 statements are verified, because other functions that lose their contract are skipped without a message.
- `-ignore_unwind_paths`, in the run over the whole file only: paths after a panic are not checked. VeriFast's help says this
  is sound only when compiling with `-C panic=abort`. `verify-panics.sh` runs without it (see "Panics").
- `-focus`, in `verify-panics.sh`: checks one function. A macro's function is checked for all types that the macro is used for.
- `-allow_assume`: allows the `assume(false)` above.
- `-allow_dead_code`: VeriFast does not report code that it finds to be unreachable.
- `-C target-feature=-neon`: leaves out `simd_contains` and `small_slice_eq`, which need the `safety` crate. The
  searchers do not call them.

## The changed VeriFast

Release 26.10 cannot check this file. It stops, for example, at struct fields of type `&str`. The patch adds what is
missing, and repairs soundness bugs that we found on the way. It has not been reviewed by VeriFast's maintainers; we
offered the changes to them in verifast/verifast#1073. **Whoever accepts this proof also relies on the patch.**

| Part of VeriFast | Lines added | What changes |
|---|---|---|
| `bin/rust` (specifications, trusted) | 2602 | Contracts of library functions, and rules about Rust's types. This proof uses the contracts listed under "Assumptions"; many of the others are for other proofs |
| `src/rust_frontend/vf_mir_exporter`, `vf_mir` | 7719 | Reads more of rustc's output, and refuses programs on which VeriFast would be unsound |
| `src/rust_frontend/vf_mir_translator` | 3405 | `str`, associated types, contracts on trait methods, loops, references into enum variants |
| `src/refinement_checker` | 2234 | Accepts that functions of a private trait become `unsafe`, and compares more than 26.10 does |
| the rest of `src` | 2736 | Support for the above in the verifier, and soundness repairs |

- **An `unsafe` trait may promise more than its types say.** This is the change that matters most for the challenge:
  the contracts of `Searcher::next` and the other methods promise char boundaries, as the trait's documentation does.
- **Why the patch is this large.** Most of the lines are soundness repairs, and support for other proofs. We chose the
  version that has had the most testing over the shortest one.
- **What is checked.** `build-verifast.sh` fetches the commit of release 26.10 from VeriFast's own repository, applies
  the patch, and stops unless the result has the expected Git tree hash. The other downloads (the Rust toolchain,
  VeriFast's package of OCaml and Z3, and one code generator) are pinned by SHA-256 or by Git commit.
- **Where it comes from.** The patched `src` and `bin` are those of commit
  `b0aab2ebdda010ad7db434b79b2cfdb7a3bb3b6e` of https://github.com/tonygair/verifast (branch
  `integration/repairs-2026-12-11-g152`), which has the history and the tests. Nothing is downloaded from there. The
  patch is the same as that of Challenge 21.

The idea of building a patched VeriFast inside a solution comes from model-checking/verify-rust-std#828. Once a release
has these changes, the proof can be called from `check-verifast-proofs.sh`, and the patch, the build script and the
workflow can go.
