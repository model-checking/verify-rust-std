# Challenge 28: float to decimal conversion, `core::num::flt2dec` (VeriFast) — PARTIAL

`original/num/imp/` holds the library's files from `library/core/src/num/imp/`, unchanged. `verified/num/imp/` is the version that VeriFast
verifies. The refinement checker shows that the verified version refines the original. `lib.rs` supplies what the files need from the rest of `core`.

**This is a partial solution.** All 12 functions of the challenge are verified, with their real bodies. But 8 helper functions that they call
are not verified: VeriFast takes them on trust (`-trust_fn`), as described under "What is assumed". The challenge doesn't say that helpers may be
assumed, so we don't claim the challenge as solved.

## What is proved
The 12 functions of the challenge's table, with debug assertions off:

| Module | Functions |
|---|---|
| `flt2dec` | `digits_to_dec_str`, `digits_to_exp_str`, `to_shortest_str`, `to_shortest_exp_str`, `to_exact_exp_str`, `to_exact_fixed_str` |
| `flt2dec::strategy::grisu` | `format_shortest_opt`, `format_shortest`, `format_exact_opt`, `format_exact` |
| `flt2dec::strategy::dragon` | `format_shortest`, `format_exact` |

Each is proved free of undefined behavior for any call that its Rust type allows: its contract asks only for what the arguments' types promise
(ownership of the buffer, a shared `Decoded`, and so on). Where the written contract has another form, a `safety_proof` shows that it follows from
the type. A failed `assert!` is a panic, not undefined behavior. In particular:
- `assume_init` (and its variants) is called only on elements that have been written;
- the lifetime laundering in Grisu's `format_shortest` and `format_exact` (`&mut *(buf as *mut _)`) is safe: the new slice ends before `buf` is
  used again (this uses `-track_raw_ref_mut`, see "Run");
- every access to the buffers is in bounds.

The functions are generic over the float type `T`. The proof covers any `T` whose trait methods satisfy their signatures; `decode`, the only
function that uses them, is one of the trusted helpers.

## What is assumed
1. **8 helper functions are not verified** (`trusted_fns.txt`, passed to VeriFast as `-trust_fn`). VeriFast checks every call to them against
   the contract it generates from their signature, which says only what their Rust types say. So the proofs of the 12 rely on these helpers
   being safe, and on nothing else about them (not on their results). None of the 8 has `unsafe` code in its source, so their safety rests on
   Rust's type safety and on the safe library functions they call. VeriFast prints the 8 names in every run.

   | Where | Helpers |
   |---|---|
   | `bignum` (`Big64x20`) | `add` |
   | `diy_float` | `Fp::normalize_to` |
   | `flt2dec` | `decoder::decode`, `round_up` |
   | `strategy::dragon` | 4 one-line wrappers of big-number operations: `mul_pow10`, `sub`, `ge`, `is_zero` |

   Why they aren't verified: they need contracts of library functions that VeriFast doesn't have yet (`zip`, `rposition`, `fill`, `all`,
   `assert_failed`). Those contracts would be trusted too. Other big-number functions are verified: `from_small`, `from_u64`, `mul_small`, `mul_pow2`, `clone`, `div_rem_upto_16`,
   `div_rem_small`, `full_div_rem`,
   `cmp` (`Ord::cmp`, using the contracts of `Index` on arrays and of `iter().cloned().rev()` and `cmp` in assumption 2), and the wrappers of
   `mul_pow2`, `mul_small`, `cmp` and `cmp_mul_small`. So are the two wrappers of the comparisons of `Ordering`, `order_eq` and `order_lt`
   (they use the contracts of assumption 2). model-checking/verify-rust-std#601 checked `Ord::cmp` earlier, with Kani (bounded).
   Dragon's `div_2pow10` and Grisu's `cached_power` are verified too: they read the `static` tables `POW10` and `CACHED_POW10`, which this
   VeriFast can read (see "The changed VeriFast"). model-checking/verify-rust-std#850 verified `div_2pow10` earlier, with VeriFast (its own
   change for reading `POW10`); #601 checked `div_2pow10` and #819 `cached_power` earlier, with Kani (bounded).
2. **Contracts of library functions,** in VeriFast's `bin/rust/std/lib.rsspec`, which VeriFast takes as true: `MaybeUninit::new`,
   `assume_init`, `[MaybeUninit<T>]::assume_init_mut`, `IndexMut` for `..end` and `start..end` on slices and for `..end` on `[u64; 20]` and `[u8; 3]`,
   `Index` for `..end` on `[u64; 20]` and `[u8; 3]` (as `IndexMut`: it panics unless `end` is within the array, and otherwise gives the first
   `end` elements, leaving them as they were), `[T]::last_mut`,
   `IntoIterator for &mut [T]` and `IterMut::next`, `u64::checked_add` and `checked_sub`, and, saying only that they return without touching
   memory, `u64::leading_zeros`, `unbounded_shr` and `carrying_mul` (on `u64` and `u8`); `==` and `<` on `Ordering`, which read both
   operands, leave them as they were, and say nothing about the answer; and `iter().cloned().rev()` on a slice of `u64` or `u8`, with `cmp` of
   two of those, which never panic, read both slices, leave them as they were, and say nothing about the answer (for other element types the
   contract can't be used); `iter_mut()` on a slice, `rev()` on its iterator, and `next` of the reversed iterator (for `div_rem_small`).
3. **Arithmetic may wrap** (`-wrapping_arithmetic`), as in a build without overflow checks, which is how std is shipped. In the second run
   (paths after a panic, see "Run"), VeriFast allows `-wrapping_arithmetic` without `-ignore_unwind_paths` only because the last `-C overflow-checks`
   setting in the rustc arguments is `off`: in such a build `+ - * << >>` and negation wrap and never panic, so the code that VeriFast checks has every
   path after a panic that the build has. VeriFast's success message then says that the result is only for builds without overflow checks.
4. **VeriFast and its refinement checker.** This VeriFast has known soundness bugs that aren't fixed, in upstream VeriFast and in our changes.
   We looked for uses of them in this proof, by searching the source and reading the compiled code. The ones closest to this proof:
   - **`&mut` made from a raw pointer** (Grisu's two laundering places): the proof uses `-track_raw_ref_mut`, which makes VeriFast follow such a
     slice and ask the proof to end it before `buf` is used again.
   - **A reference to a local, made through a raw pointer.** The verified copy makes seven (`&*(o as *const Ordering)` in Dragon's
     `format_shortest`, and `&*(decoded as *const Decoded)` in the four `to_*_str` functions). VeriFast doesn't check that the local outlives it.
     Each is used only while its local exists, by reading.
   - **Skipped functions.** With `-skip_specless_fns`, VeriFast doesn't verify a function without a contract. `verify.sh` checks that each of the
     12 is verified. The trait calls of the 12 go only to std's own impls, to the closure parameter `F`, and to `Big64x20::clone`, which is
     verified (read in rustc's MIR).
5. **Rules of VeriFast's library that are marked as unchecked.** All five are already in release 26.10. For each, the mark says that nobody has
   checked it, and we have not either. That is not a claim that it is wrong.
   - `frac_borrow_implies_scaled` in `bin/rust/rust_belt/lifetime_logic.rsspec`. The proof calls it by name in seven lemmas of `verified/lib.rs`:
     `share_part_u8`, `lend_u64`, `lend_i16`, `lend_bool`, `const_str_share`, `lend_Big` and `lend_Ordering`. The comment above the block it is in reads:
     "Not in RustBelt; TODO: check soundness!". Our patch changes this rule: it adds the precondition `0 < coef`, which release 26.10 lacks; the mark is
     unchanged. We rely on the rule being true as the patched VeriFast states it.
   - `open_frac_borrow_for_init_ref_lemma` and `close_frac_borrow_for_init_ref_lemma`, in the same file, unchanged by the patch. They are called as a
     pair by name in `init_ref_Big8x3` and `init_ref_Big64x20` (`verified/num/imp/bignum.rs`). The comment above them reads: "Lemmas for proving
     init_ref_S proof obligations. Not in RustBelt; TODO: check soundness!". We rely on them being true as VeriFast states them.
   - `reborrow_slice_ref` and `reborrow_str_ref` in `bin/rust/aliasing.rsspec`, unchanged by the patch. They do not appear in the proof by name: VeriFast
     inserts a call wherever the code takes a new shared reference to a slice or a `str` from an existing shared reference. `reborrow_slice_ref` is
     used by 9 functions and lemmas of the proof, among them `digits_to_dec_str`, `digits_to_exp_str` and `to_shortest_str`; `reborrow_str_ref` by 4,
     among them `to_shortest_str`, `to_shortest_exp_str` and `to_exact_exp_str`. They say that the new reference equals the old one, and that this does not panic. They ask for
     nothing (`req true; // TODO`), so VeriFast does not check here that the memory is still there. They give no permission to read it. So we rely on the
     old reference being valid, which nothing here checks.

## What is not proved
- **Builds with debug assertions on.** The refinement check passes with them on and off, but VeriFast verifies only builds with them off. With
  them on, `debug_assert!` makes references that the proof has no ghost code for, and 4 of the 12 don't verify (`format_shortest_opt`,
  `format_exact_opt`, `to_exact_fixed_str` and Dragon's `format_exact`). The helper `mul_pow2` doesn't either: its assertion passes a closure to
  `all`.
- The 8 helpers (above).
- What happens while unwinding after a panic (`-ignore_unwind_paths`), except in the functions of the table under "Run"; termination; and the
  absence of panics.
- The results beyond safety, such as that the digits are correct.
- **Two functions that are safe in the original are `unsafe` in `verified/`:** `determine_sign` and `round_and_weed`. Their contracts are proved,
  and so is every call to them in this crate. Not proved: that any safe code could call them. Both are private.

## How the verified version differs
The refinement checker accepts all of these. They are:
- **Wrappers in `dragon.rs`** (`…__VeriFast_wrapper`): each big-number operation of the two Dragon functions (`mul_pow2`, `mul_small`,
  `mul_pow10`, `cmp`, `>=`, `is_zero`, `sub`, `mul_small` followed by `cmp`) and the two comparisons of `Ordering` (`==`, `<`) is a call of a
  one-line function. The refinement checker inlines them, so what is checked is the original sequence of operations.
- **Fresh references:** `&*(x as *const T)` makes a new shared reference from an existing one, so that the proof can give it its own lifetime: in
  `div_rem_upto_16` (eight), `cmp_mul_small__VeriFast_wrapper` (one), the two Grisu wrappers (two each), Dragon's `format_shortest` (three) and
  `format_exact` (two), and the four `to_*_str` functions (one each).
- **`unsafe fn`:** `determine_sign` and `round_and_weed` (see "What is not proved").
- **`original-directives/`** is `original/` with six `/*@~mut@*/` directives in `mod.rs`. VeriFast then treats those immutable locals as `mut`, so
  their borrows are tracked. The refinement checker shows, ignoring directives, that it is the same program as `original/`.

## Run
**This proof uses a changed VeriFast**: release 26.10 plus `verifast-26.10.patch` (see "The changed VeriFast"). To build it and check everything, on
Linux (x86_64) or macOS (arm64), in this folder:

```
bash build-verifast.sh ~/vf-ch28 && PATH=~/vf-ch28/bin:$PATH VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
```

`.github/workflows/verifast-challenge-28.yml` runs the same two scripts. VeriFast takes about 25 minutes on the whole crate. `verify.sh` needs the
Rust toolchain that this VeriFast uses, which `build-verifast.sh` installs.

`verify.sh` stops with an error unless all of this holds:
- the nine files of `original/num/imp/` are the library's;
- VeriFast reports 0 errors, that 8 functions are NOT VERIFIED (`-trust_fn`), and that it verified each of the 12, none of which is trusted;
- in a second run, each function named in `panic_fns.txt` is verified also on the paths after a panic (see below);
- the refinement checker finds no errors, with debug assertions on and off, in two steps (`original/` to `original-directives/` to `verified/`);
- the proof has no `assume` statement and no assumed function body.

The options for VeriFast: `-skip_specless_fns` (functions without a contract aren't verified), `-ignore_unwind_paths` (paths after a panic aren't
checked), `-wrapping_arithmetic` (assumption 3), `-track_raw_ref_mut` (assumption 4), `-allow_dead_code` (the disabled `debug_assert!`s), and
`-trust_fn` for each of the 8 helpers (assumption 1). The proof is for aarch64 with `-C target-feature=-neon`.

**Second run: the paths after a panic.** The first run is unchanged. A second one checks, one function at a time (`-focus`), each function named
in `panic_fns.txt` (its full name, as VeriFast prints it) with the same options except `-ignore_unwind_paths`: so every path after a panic in
that function is checked too, and its contract says what holds if it panics (`on_unwind_ens`). It runs with `-wrapping_arithmetic` and
`-C overflow-checks=off` (assumption 3), and `verify.sh` checks that VeriFast's success message says so. The other functions don't pass this
run yet. If `panic_fns.txt` is empty, the second run is skipped. model-checking/verify-rust-std#850 was the first Ch28 entry to check the
paths after a panic, also with wrapping arithmetic allowed there (its own VeriFast change, written differently from ours), and the first to
check Dragon's `format_shortest` and `format_exact` there.

| Module | Functions verified also on the paths after a panic |
|---|---|
| `bignum.rs` | `from_small`, `clone`, `mul_small` and `Ord::cmp`, each for `Big64x20` and `Big8x3`; `mul_small` gives back its open borrow, `Ord::cmp` what it has lent (its safety proof ends it); `from_small` and `clone` cannot panic |
| `diy_float.rs` | `Fp::mul`, `Fp::normalize`: cannot panic |
| `flt2dec/estimator.rs` | `estimate_scaling_factor`: cannot panic |
| `flt2dec/mod.rs` | `determine_sign`, `estimate_max_buf_len`: cannot panic; `digits_to_dec_str` and `digits_to_exp_str` (two of the 12): say what is held at each panic, and their safety proofs give the caller back what its types promise; `to_shortest_str`, `to_shortest_exp_str`, `to_exact_exp_str` and `to_exact_fixed_str` (four of the 12): after a panic they give back the thread token and the lifetime token of `'a`, ending what they hold with `on_unwind` blocks (T5), except where they write `parts` themselves: there they say what is held (`tos_at`), and their safety proofs end it (`tos_recover`) |
| `strategy/dragon.rs` | `order_eq` and `order_lt` wrappers: cannot panic; `div_rem_upto_16`, and the `mul_pow2` and `mul_small` wrappers: say what is held after a panic; the `cmp` and `cmp_mul_small` wrappers: give back the thread token and their lifetime token (and `cmp_mul_small` its `*y`), ending their loans in `on_unwind` blocks (T5); `format_shortest` (one of the 12): gives back the thread token and the lifetime tokens of `'a` and of `d`'s share, with an `on_unwind` block at each of its 39 places that can panic (they end the loans and lifetimes open there, close `buf`'s borrow again and split the local big numbers into their fields, as VeriFast frees a local) |
| `strategy/grisu.rs` | `max_pow10_no_more_than`: cannot panic; `cached_power`: panics only at its table's bounds check, and gives the thread token back; `format_shortest_opt` and `format_exact_opt` (two of the 12), with their safety proofs; `round_and_weed` (panics only on an empty buffer) and `possibly_round`, each checked together with the function it is nested in; `format_shortest` (one of the 12): after a panic in Dragon's fallback, what Dragon gives back; after one in `format_shortest_opt`, what that gives back, which its safety proof ends |

So 34 functions are verified also on the paths after a panic (`panic_fns.txt`), 10 of them of the 12.

For Dragon's `format_shortest`, three lines of code are laid out over two lines (an `assert!` whose condition calls two methods, and two
writes `buf[i] = MaybeUninit::new(..)`), and the final `buf[..i].assume_init_ref()` takes a binding first, as the argument of `round_up`
already did: an `on_unwind` block covers the one call, `assert!` or index on its next line. The code is otherwise unchanged; the
refinement checker checks that.

Some results in the table rest on contracts that this run does not check. **The second-run results of `mul_pow2__VeriFast_wrapper` and of
Dragon's `format_shortest` rely on `Big::mul_pow2`'s `on_unwind_ens`, and that of `format_shortest` also on `Big::from_u64`'s; neither
is verified in that run** (both are in the list below). Grisu's `format_shortest` relies on Dragon's, so on both too. If either clause
were false, those results after a panic could be false too.

Not yet verified on the paths after a panic, and why:
- `mul_pow2` and `from_u64` (`bignum.rs`): an index can panic inside a loop with a `req`/`ens` spec, and VeriFast does not yet support
  leaving such a loop by a panic ("Returning out of a requires-ensures loop is not yet supported"). An `on_unwind` block in the loop does
  not help: the path after the panic still leaves the loop as a return. With an invariant in place of the `req`/`ens`, `from_u64`'s
  loop leaks the big number's fields, which the loop holds but does not need: a loop with an invariant keeps everything, and the spec of
  `u64::unbounded_shr` (`ens true`) does not say that the loop runs at most once on a 64-bit digit.
- Dragon's `format_exact` and Grisu's `format_exact` (which falls back to it): see "Dragon's `format_exact`" below.
- `div_2pow10`, `div_rem_small` and `full_div_rem`: not tried in this run.

**Dragon's `format_exact`.** Its proof splits the body into blocks with a `req`/`ens` contract (written as a `loop` that ends in
`break`), to keep VeriFast's time down. Inside them are calls that can panic (`mul_pow10`, `add`, `ge`, `mul_small`, the `mul_pow2` and
`cmp` wrappers, a write into `buf`), and the path after such a panic leaves the block as a return: VeriFast refuses it with "Returning
out of a requires-ensures loop is not yet supported", even with an `on_unwind` block at the call. Without those contracts (plain
blocks) that error goes, but the first run of `format_exact` alone takes much longer (1511 s with them; without them it had not finished
after 2550 s on the same machine), and about 40 places that can panic would each need an `on_unwind` block. So it is not done.

**Negative tests.** `../flt2dec-negative/` holds 42 planted faults, each a patch to `verified/`: 24 false postconditions (one for each of
the 12 functions and for 12 verified helpers) and 18 changed bodies. Its `verify.sh` checks that each one is refused: by VeriFast, or, for
the four that change only what the code computes, by the refinement checker. All 42 are refused on this VeriFast. They are checked with
the options of the first run; the second run has no negative tests yet.

## The changed VeriFast
Release 26.10 cannot check these files. The patch adds what is missing, and repairs soundness bugs that we found on the way. It has not been
reviewed by VeriFast's maintainers; we offered the changes to them in verifast/verifast#1073. **Whoever accepts this proof also relies on the patch.**

| Part of VeriFast | Lines added | What changes |
|---|---|---|
| `bin/rust` (specifications, trusted) | 2787 | Contracts of library functions, and rules about Rust's types |
| `src/rust_frontend/vf_mir_exporter`, `vf_mir` | 7873 | Reads more of rustc's output (including the value of an immutable `static`), and refuses programs on which VeriFast would be unsound |
| `src/rust_frontend/vf_mir_translator` | 3882 | `str`, associated types, contracts on trait methods, loops, references into enum variants, `-track_raw_ref_mut`, drops and loops on the paths after a panic, reads of a `static`, `on_unwind` blocks |
| `src/refinement_checker` | 2237 | Accepts that private functions become `unsafe`, and compares more than 26.10 does |
| the rest of `src` | 2843 | Support for the above in the verifier (`-trust_fn`, `-wrapping_arithmetic`, safety proofs for both runs), and soundness repairs |

- **The change to closures.** A verified closure can now read through a shared reference to a `bool`, `char` or integer, which the proof of
  `mul_pow2` needs. A closure whose signature mentions a lifetime can no longer be passed or called. We checked this with two rounds of attacks:
  the first found a use-after-free, which the second commit closes; the second found none. VeriFast's maintainers have not reviewed it.
- **The change to reborrows.** For a reborrow of an immutable parameter (`&*x`, for `x: &T`), VeriFast now uses the existing `create_ref`
  contract when the proof has run `precreate_ref` on it, and otherwise the old one. It adds no specification. The proofs of `order_eq` and
  `order_lt` need it. We checked it with one round of attacks, which found no unsound program. VeriFast's maintainers have not reviewed it.
- **Three changes for the paths after a panic.** A loop spec is accepted in a `for` or `while` loop that has something to drop after a panic; a
  struct's own `drop` contract is used also when the paths after a panic are checked; and (a soundness repair) the generic drop of a value now
  returns or unwinds, so a function that drops a value whose drop can panic can no longer claim `on_unwind_ens false`. They add no specification.
  With `-ignore_unwind_paths` (the first run) nothing changes.
- **`-wrapping_arithmetic` with the paths after a panic checked,** only when the last `-C overflow-checks` setting in the rustc arguments is `off`
  (assumption 3). It adds no specification. Before, VeriFast refused `-wrapping_arithmetic` without `-ignore_unwind_paths`.
- **Reading a `static` (T1).** VeriFast 26.10 can't read a `static` table. Now, for a `static` that nothing can write (not `static mut`, not
  foreign, not thread-local, no `UnsafeCell`, and no link attribute such as `#[no_mangle]` or `#[linkage]` that lets the linker swap it), the
  exporter sends the value that rustc computed for it. VeriFast uses that value only when the reference has exactly the static's own type. Two
  new trusted contracts in `lib.rsspec` give a read-only permission to that value; only the translator calls them. Writing such a `static` is
  undefined behavior, so its memory holds that value for the whole run. The refinement checker now also compares the type of a pointer to a
  `static`. Two rounds of attacks found holes (reading a `static` at another type; link attributes); both are closed, and every attack
  program is now refused, except three whose claims are true. A third round, on the final version, found none. A linker script outside the
  source could still swap a `static`; that is assumed not to happen. `div_2pow10` and `cached_power` need it. The same commit lets VeriFast
  use `&`, `|` and `^` on two `bool`s; verifast/verifast#1110 makes that change too, written independently and published first.
- **One safety proof for both runs (T3).** With `-ignore_unwind_paths`, a call cannot unwind, so in a `safety_proof` VeriFast accepts exactly
  `let o = call(); match o { returning(x) => { .. } unwinding => { .. } } ..` and checks it as if `x` were the call's result; the
  `unwinding` arm is checked in the second run. Anything else is checked as before.
- **A fact about results in the second run (T4).** When the paths after a panic are checked, a call made by real code that returns a pointer
  to a `Sized` type now gets the fact it gets in the first run: the pointer has no metadata. It does not decide whether the call unwound.
  `digits_to_dec_str` and `digits_to_exp_str` need it, for their byte-string literals. One round of attacks on T3 and T4 found that the first
  T4 gave the fact to more values than calls' results; it was narrowed, and all the attack programs were run again.
- **Ghost code on the path after a panic (T5).** Without it, no ghost code runs after a panic. So a function that has lent a local (the four
  `to_*_str` functions lend `full_decoded` to the closure `F`) cannot end the loan there, and VeriFast cannot free the local. Now a ghost block
  `//@ on_unwind { S }` on the line just before a call, an `assert!` without a message, or a statement with a drop means: if that call, check
  or drop panics, run S first, before the locals are freed, `on_unwind_ens` is checked and the leak check runs. S is checked as ordinary ghost
  code: it cannot write real memory or real locals, name the call's result, return, or make a resource from nothing; it can only use, rearrange
  or give up (`leak`) what is held. In the first run (`-ignore_unwind_paths`) S is only parsed, so the first run says nothing about S.
  VeriFast refuses a block with no such site on the next line ("no site"), with more than one, or with only a call that VeriFast evaluates
  itself; two blocks for one line; and a block inside other ghost code, a lemma or a safety proof. These are not sites, so a block before them
  is refused as "no site": `assert!` with a message, `assert_eq!`, `panic!` (with or without a message), and any line in a closure's body.
  A line with `?` has two sites (the call and the `?`), and a line such as `parts[0] = MaybeUninit::new(..)` has more than one too, so both
  are refused; where the `to_*_str` functions write `parts`, they say in `on_unwind_ens` what is held instead (`tos_at`). Ghost names declared
  inside a `let_lft` block around the site may not be used in S. VeriFast keeps such names in scope after the block, so this rule is an
  explicit refusal (VeriFast checks the names S uses), not ordinary scoping. One round of attacks (15 programs) found no false claim accepted
  in the second run. It adds no specification. VeriFast's maintainers have not reviewed it. model-checking/verify-rust-std#850 was first
  to run user ghost code on the path after a panic (its own change, one block per function); T5 is written independently, one block per site.
- **More trusted contracts,** in `bin/rust/std/lib.rsspec`: `==` and `<` on `Ordering`; `Index` for `..end` on `[u64; 20]` and `[u8; 3]`;
  `iter().cloned().rev()` on a slice of `u64` or `u8`, with `cmp` of two of those; and `iter_mut()`, `rev()` and the reversed iterator's
  `next` (assumption 2).
- **What is checked.** `build-verifast.sh` fetches the commit of release 26.10 from VeriFast's own repository, applies the patch, and stops unless
  the result has the expected Git tree hash. The other downloads are pinned by SHA-256 or by Git commit.
- **Where it comes from.** The patched `src` and `bin` are those of commit `6bfe678dfe8a8772459968d4b8abbf5c526f5d7b`, which is
  `ffb07dde6122d52081ec51f34e53838436e11bb2` plus one commit, T5 (with its tests); that commit is not yet published.
  `ffb07dde` is `aa8515da` plus five commits: T4; T3; T1; the trusted contracts that T1 uses and those for `iter_mut()`, `rev()` and `next`; and tests of T1, which change
  neither `src` nor `bin`. `aa8515da` is `8fa5c41b` plus
  seven commits: the three changes for the paths after a panic; the trusted specifications for `Index` on `[u64; 20]` and `[u8; 3]` and for
  `iter().cloned().rev()` and `cmp`; `-wrapping_arithmetic` with the paths after a panic checked; a test of those specifications, which
  changes neither `src` nor `bin`; and a change to comments only, which marks those specifications and that flag approved. `8fa5c41b` is `204888d5` plus six commits (the trusted specifications for `IndexMut` on `[u64; 20]` and
  `[u8; 3]` and for `u8::carrying_mul`; the one for `u64::unbounded_shr`; two changes to closures, which add no specification; the trusted
  specifications for `==` and `<` on `Ordering`; and the change to reborrows, which adds none). They are in https://github.com/tonygair/verifast
  (branch `integration/ch28-trust-2026-12-15`), which has the history and the tests. Nothing is downloaded from there.

The idea of building a patched VeriFast inside a solution comes from model-checking/verify-rust-std#828. Once a release has these changes, the proof
can be called from `check-verifast-proofs.sh`, and the patch, the build script and the workflow can go.
