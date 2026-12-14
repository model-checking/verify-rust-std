# Challenge 21: `StrSearcher` in `core::str::pattern` (VeriFast)

`original/str/pattern.rs` is `library/core/src/str/pattern.rs` (main f94155ef) with eight adjusted lines (shown
below; none is in `StrSearcher`). `verified/str/pattern.rs` is the same file with VeriFast annotations. The
refinement checker shows that `verified/` refines `original/`. The folder name has a suffix because the same
library file is also the subject of Challenge 20, whose proof is separate.

## Run

**This proof uses a changed VeriFast**: release 26.10 plus `verifast-26.10.patch` (see "The changed VeriFast"). To
build it and check everything, on Linux (x86_64) or macOS (arm64), in this folder:

```
bash build-verifast.sh ~/vf-ch21 && PATH=~/vf-ch21/bin:$PATH VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
```

Expected: 0 errors, 2285 statements verified, no refinement errors. `.github/workflows/verifast-challenge-21.yml` runs
the same two scripts. In a clean Ubuntu 24.04 container with 4 cores and 16 GB, the build took 3.5 minutes (downloads
included) and the checks took 4 minutes. The whole needs 4.6 GB of disk. The checks use less than 400 MB of memory; the
whole run, file cache included, stayed under 6 GB. Both scripts were also run on an arm64 Mac.
On a Mac, `gcc` must be Apple's: the build fails if a GNU `gcc` comes first on the PATH.

The proof is for aarch64 with a 64-bit `usize` and `-C target-feature=-neon`. `verify.sh` checks the code with debug
assertions on. With `-C debug-assertions=off` added, both tools pass as well (2281 statements); CI does not run that.

## What is proved

The type invariant `C` is the predicate `<StrSearcher>.own`. Haystack and needle are valid UTF-8, and:

- empty needle: `position` and `end` are in range and on char boundaries;
- one-byte needle: the same, and the byte is the needle and is ASCII;
- Two-Way: the same for `position` and `end`; the critical positions and the period are in range; in the
  short-period case, `period` is a period of the needle, the critical positions fit it, and the remembered prefix
  and suffix (`memory`, `memory_back`) do match the haystack, unless the window no longer fits in it.

1. **A new searcher satisfies `C`.** `StrSearcher::new` is verified, with `TwoWaySearcher::new`, `maximal_suffix`
   and `reverse_maximal_suffix`. This includes the facts about the period and the critical factorization. The
   body of one helper, `byteset_create`, is assumed (T1 below). The entry point of the `Pattern` trait,
   `<&str as Pattern>::into_searcher`, is verified too: it calls `StrSearcher::new` and returns a searcher that
   satisfies `C`.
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

- **A3, one stated trusted rule**: `upcast_refl<T>(x: T)` in `upcast_rule.rsspec`, which `verify.sh` loads with
  `-extern_spec`; the shipped VeriFast patch does not change. It says `upcast::<T, T>(x) == x` for every type `T`:
  subtyping only concerns lifetimes, so casting a value to its own type changes nothing. VeriFast asks for a proof that
  a `StrSearcher` stays valid when its lifetimes are shortened; the lemma `StrSearcherImpl_upcast_id` proves the one
  case needed (the field of type `StrSearcherImpl`) from the rule. This is broader than the former `assume(false)`,
  which covered one enum. The file says what must not change: keep the capital `T`, do not add `?Sized`, and
  `cast_pointer_metadata` must stay the identity between equal pointee types. An independent attack on the rule found
  nothing. The proof has no `assume(false)` any more.
- **T1, the one `assume_correct`**: the body of `TwoWaySearcher::byteset_create`,
  `bytes.iter().fold(0, |a, &b| (1 << (b & 0x3f)) | a)`, is not verified. Its contract says only that it reads the
  bytes and leaves them as they are. Nothing is assumed about the result. `StrSearcher::new` calls it.
  `verify.sh` checks that there is no `assume(` in the proof, that `assume_correct` occurs once (T1), and that
  `upcast_rule.rsspec` holds exactly one lemma (A3).
- **Specifications of library functions** (in VeriFast's `bin/rust`; the functions are not verified here).
  - In the `slice` module, which the challenge lets us assume: `get`, `get_unchecked`, range indexing, `==` on
    `[u8]`, and `memchr`/`memrchr` (only that a returned index is in range and holds the byte).
  - Beyond the challenge's own list of assumptions: `next` and `next_back` of `Chars` (`str/iter.rs`); `chars`,
    `as_bytes`, `len`, `is_empty`, `ceil_char_boundary`, `floor_char_boundary` and range indexing of `str`;
    `char::len_utf8`; `cmp::min` and `cmp::max`; `usize::wrapping_sub`; and iteration over `Range<usize>` and
    `Rev<Range<usize>>` (`into_iter`, `next`, `rev`).
- **Lemmas of VeriFast's library that are marked as unchecked** (T2 is the `init_ref` pair, T3 is `frac_borrow_sep`).
  `frac_borrow_sep`, `open_frac_borrow_for_init_ref_lemma` and
  `close_frac_borrow_for_init_ref_lemma` are marked "Not in RustBelt; TODO: check soundness!" in VeriFast. The first
  is used to get the bytes of a shared `&str` when a searcher is created; the other two are used for shared
  references to a `TwoWaySearcher`. We have an informal argument for them, and no
  machine-checked proof.
- **Other rules without a proof.** Like every VeriFast proof for Rust, this one uses the basic rules of VeriFast's
  library for lifetimes, references, arrays and lists. The patch adds one that this proof calls, `close_tuple_2_own`: a
  pair is owned if both of its parts are. It is used for the pair `(usize, usize)`.
- **The contract of the unsafe traits `Searcher` and `ReverseSearcher`.** Their methods are safe functions, but the
  traits' documentation promises char boundaries. We state that promise as the methods' contract. Implementations
  in this file that have a contract are checked against it; implementations in other crates are trusted to keep
  it, as in Rust. The char searchers are in this file but are skipped here.
- **VeriFast itself.** The VeriFast version used here has known soundness bugs. We checked this proof against each one
  known to us on 2026-12-07 and found none that it relies on. This does not rule out bugs not yet found.
  - Many of them are repaired in this version. One more, found on 2026-12-11, is repaired in it too.
  - Older versions had a bug where the contracts of some `str` and slice functions did not ask that the memory is still
    there. This version repairs it, and the proof was changed for it: indexing a `str` or a slice, and `get` and
    `get_unchecked` with an index, now need permission to read the memory. The lemmas `array_open_elem` and
    `array_close_elem` (and their `bytes_` forms) lend that permission for the call and take it back. The code is
    unchanged.
  - The rest we checked by inspection, also of the MIR. Most need something that this code does not have: raw pointers,
    `UnsafeCell`, transmutes, function pointers, statics. Some let a proof use a reference whose memory is gone.
    The code has no raw pointers, and the only unsafe library function that the verified functions call is
    `get_unchecked` on slices, so the compiler's borrow checker excludes such references here.

## Flags

- `-skip_specless_fns`: functions without a contract are not verified. VeriFast lists the skipped methods of
  unsafe traits, and `verify.sh` fails if `StrSearcher` is among them. It also fails unless exactly 2285 statements are
  verified, because other functions that lose their contract are skipped without a message.
- `-ignore_unwind_paths`: paths after a panic are not checked. VeriFast's help says this is sound only when
  compiling with `-C panic=abort`. The LinkedList and RawVec proofs use it too.
- `-allow_assume`: allows T1 (`assume_correct`).
- `-extern_spec upcast_rule=upcast_rule.rsspec`: loads A3.
- `-allow_dead_code`: VeriFast does not report code that it finds to be unreachable.
- `-C target-feature=-neon`: leaves out `simd_contains` and `small_slice_eq`, which need the `safety` crate. The
  searcher does not call them.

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
- **Why the patch is this large.** An earlier form of this proof passed with a patch of about 3500 added lines, but that
  one leaves known soundness bugs open. The rest of the lines are mostly soundness repairs,
  and support for other proofs. We chose the version that has had the most testing over the shortest one.
- **What is checked.** `build-verifast.sh` fetches the commit of release 26.10 from VeriFast's own repository, applies
  the patch, and stops unless the result has the expected Git tree hash. The other downloads (the Rust toolchain,
  VeriFast's package of OCaml and Z3, and one code generator) are pinned by SHA-256 or by Git commit.
- **Where it comes from.** The patched `src` and `bin` are those of commit
  `b0aab2ebdda010ad7db434b79b2cfdb7a3bb3b6e` of https://github.com/tonygair/verifast (branch
  `integration/repairs-2026-12-11-g152`), which has the history and the tests. Nothing is downloaded from there.

The idea of building a patched VeriFast inside a solution comes from model-checking/verify-rust-std#828. Once a release
has these changes, the proof can be called from `check-verifast-proofs.sh`, and the patch, the build script and the
workflow can go.
