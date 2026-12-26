# Challenge 28: float to decimal conversion, `core::num::flt2dec` (VeriFast) — PARTIAL

`original/num/imp/` holds the library's files from `library/core/src/num/imp/`, unchanged. `verified/num/imp/` is the version that VeriFast
verifies. The refinement checker shows that the verified version refines the original. `lib.rs` supplies what the files need from the rest of `core`.

**This is a partial solution.** All 12 functions of the challenge are verified, with their real bodies. But 1 helper function that they call,
`Fp::normalize_to`, is not verified: VeriFast takes it on trust (`-trust_fn`), as described under "What is assumed". The challenge doesn't say
that helpers may be assumed, so we don't claim the challenge as solved.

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
function that uses them, is verified, with the default body of `FloatExt::integer_decode` (generic over `Self::Int`) and the impls of the
trait fns they call for f16, f32, f64 and u16, u32, u64.

## What is assumed
1. **1 helper function is not verified** (`trusted_fns.txt`, passed to VeriFast as `-trust_fn`): `diy_float::Fp::normalize_to`. VeriFast
   checks every call to it against the contract it generates from its signature, which says only what its Rust type says. So the proofs of the
   12 rely on this helper being safe, and on nothing else about it (not on its result). It has no `unsafe` code in its source, so its safety
   rests on Rust's type safety and on the safe library functions it calls. VeriFast prints its name in every run.

   Why it isn't verified: its `assert!` with a formatted message needs a contract of the panic-formatting machinery (`assert_failed` and
   `core::fmt`) that VeriFast doesn't have yet; that contract would be trusted too. The other helpers that the 12 call are verified.
   `decoder::decode` is verified, with the default body of
   `FloatExt::integer_decode`, the `CastInto<i16>` casts of `u16`, `u32` and `u64`, the f16, f32 and f64 impls of `to_bits`, `classify` and
   `min_pos_norm_value`, and five one-line wrappers of integer operations in `traits.rs`, which the refinement checker inlines. Other big-number functions are verified: `from_small`,
   `from_u64`, `mul_small`, `mul_pow2`, `add` and `sub` (using `zip` and `carrying_add`, assumption 2), `partial_cmp` (for `>=`), `mul_digits`
   with its inner `mul_inner` and `digits` (using `enumerate` and `carrying_mul_add`, assumption 2),
   `is_zero` with its closure (using `Iterator::all`, assumption 2), `full_mul_add`, `clone`, `div_rem_upto_16`,
   `div_rem_small`, `full_div_rem`,
   `cmp` (`Ord::cmp`, using the contracts of `Index` on arrays and of `iter().cloned().rev()` and `cmp` in assumption 2), and the wrappers of
   `mul_pow2`, `mul_small`, `cmp`, `cmp_mul_small`, `sub`, `>=`, `is_zero` and `mul_pow10` (Dragon's `mul_pow10` itself is verified too, reading the
   `static` tables `POW10` and `POW5TO16` .. `POW5TO256`). So are the two wrappers of the comparisons of `Ordering`, `order_eq` and `order_lt`
   (they use the contracts of assumption 2). model-checking/verify-rust-std#601 checked `Ord::cmp` earlier, with Kani (bounded).
   `round_up` is verified, with its closure and `rposition__VeriFast_wrapper` (using `rposition` and `fill`, assumption 2). For `round_up`, we
   read model-checking/verify-rust-std#850's proof, which verified it first, and took from it the idea of doing the search in a function of its
   own, whose lifetime parameter is the iterator's lifetime. Our contracts, proof steps and VeriFast change are our own; none of #850's text
   is used.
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
   contract can't be used); `iter_mut()` on a slice, `rev()` on its iterator, and `next` of the reversed iterator (for `div_rem_small`);
   `PartialOrd::partial_cmp` and its default `ge`, as the contracts of safe functions with those signatures (for `>=`); `iter::zip` of a
   `&mut [T]` and a `&[T]` and its `next` (for `add` and `sub`); `enumerate()` on a slice iterator and `next` of the result, which gives the
   index and the address of the next element and asks for a read part of the elements still to come (for `mul_digits`); and, saying only that
   they return without touching memory, `carrying_add` (on `u64` and `u8`) and `carrying_mul_add` (on `u8`, `u16`, `u32` and `u64`).
   For `is_zero` and `round_up`: `Iterator::all` and `rposition` on a slice iterator, each the contract of a safe function with its signature,
   for a closure whose body VeriFast verifies (`is_verified_closure`, as `map` asks; a type of the program that implements `FnMut` is
   refused); nothing about the result; `fill` on a `[u8]`; and `IndexMut` for `start..` on slices. Each of these is marked
   `TRUSTED (Ch28 ...)` in `lib.rsspec`, with the std source it follows.
   `[T]::iter`, `[T]::is_empty`, and `Index` for `..end` and `start..` on slices ask for evidence that the slice's memory is still there:
   read permission for its elements, or the share of a slice with the same element pointer and length together with a part of the
   lifetime's token (`slice_alive` and `whole_slice`). Both rules are stated on the slice's element pointer and length, not on the slice
   value, so that ghost code can show them for a slice that exists only inside one expression (`self.base[..sz].iter()`, `parts[..n]`).
   What is trusted beyond the rule on the slice value: that a slice's share depends only on its element pointer and length, which is how
   VeriFast defines it.
3. **Arithmetic may wrap** (`-wrapping_arithmetic`), as in a build without overflow checks, which is how std is shipped. In the second run
   (paths after a panic, see "Run"), VeriFast allows `-wrapping_arithmetic` without `-ignore_unwind_paths` only because the last `-C overflow-checks`
   setting in the rustc arguments is `off`: in such a build `+ - * << >>` and negation wrap and never panic, so the code that VeriFast checks has every
   path after a panic that the build has. VeriFast's success message then says that the result is only for builds without overflow checks.
4. **VeriFast and its refinement checker.** This VeriFast has known soundness bugs that aren't fixed, in upstream VeriFast and in our changes.
   We looked for uses of them in this proof, by searching the source and reading the compiled code. The ones closest to this proof:
   - **`&mut` made from a raw pointer** (Grisu's two laundering places): the proof uses `-track_raw_ref_mut`, which makes VeriFast follow such a
     slice and ask the proof to end it before `buf` is used again.
   - **A reference to a local, made through a raw pointer.** The verified copy makes seven (`&*(o as *const Ordering)` in Dragon's
     `format_shortest`, and `&*(decoded as *const Decoded)` in the four `to_*_str` functions). This VeriFast takes a local's memory when its
     storage ends (StorageDead), so each of them has to be ended before that, and VeriFast checks that they are.
   - **Skipped functions.** With `-skip_specless_fns`, VeriFast doesn't verify a function without a contract. `verify.sh` checks that each of the
     12 is verified. The trait calls of the 12 go only to std's own impls, to the closure parameter `F`, and to `Big64x20::clone`, which is
     verified (read in rustc's MIR).
5. **Rules of VeriFast's library that are marked as unchecked.** All three are already in release 26.10. For each, the mark says that nobody has
   checked it, and we have not either. That is not a claim that it is wrong.
   - `frac_borrow_implies_scaled` in `bin/rust/rust_belt/lifetime_logic.rsspec`. The proof calls it by name in seven lemmas of `verified/lib.rs`:
     `share_part_u8`, `lend_u64`, `lend_i16`, `lend_bool`, `const_str_share`, `lend_Big` and `lend_Ordering`. The comment above the block it is in reads:
     "Not in RustBelt; TODO: check soundness!". Our patch changes this rule: it adds the precondition `0 < coef`, which release 26.10 lacks; the mark is
     unchanged. We rely on the rule being true as the patched VeriFast states it.
   - `open_frac_borrow_for_init_ref_lemma` and `close_frac_borrow_for_init_ref_lemma`, in the same file, unchanged by the patch. They are called as a
     pair by name in `init_ref_Big8x3` and `init_ref_Big64x20` (`verified/num/imp/bignum.rs`). The comment above them reads: "Lemmas for proving
     init_ref_S proof obligations. Not in RustBelt; TODO: check soundness!". We rely on them being true as VeriFast states them.
   Release 26.10 marks two more: `reborrow_slice_ref` and `reborrow_str_ref` in `bin/rust/aliasing.rsspec` asked for nothing (`req true; // TODO`),
   so a new shared reference to a slice or a `str` made from an existing one (`&*s`, also inside `s.len()`, `&s[..n]`, or passing or returning
   `s`) was accepted even after the memory was freed. Our patch replaces them (reborrow-req, below): each such reborrow now has to show that
   the memory is still there, and the TODO is gone. That rule is ours and is trusted (see "What is not proved").

## What is not proved
- **Builds with debug assertions on.** The refinement check passes with them on and off, but VeriFast verifies only builds with them off. With
  them on, `debug_assert!` makes references that the proof has no ghost code for, and 4 of the 12 don't verify (`format_shortest_opt`,
  `format_exact_opt`, `to_exact_fixed_str` and Dragon's `format_exact`). The helper `mul_pow2` doesn't either: its assertion passes a closure to
  `all` (which has a contract now, assumption 2, but this build of `mul_pow2` was not tried again with it).
- The 1 helper, `Fp::normalize_to` (above).
- What happens while unwinding after a panic (`-ignore_unwind_paths`), except in the functions of the table under "Run"; termination; and the
  absence of panics.
- The results beyond safety, such as that the digits are correct.
- **One function that is safe in the original is `unsafe` in `verified/`:** `round_and_weed`. Its contract is proved, and so is every call
  to it in this crate. Not proved: that any safe code could call it. It is private. (`determine_sign` was `unsafe` here too until 24 Dec;
  it is safe again, see below.)

## How the verified version differs
The refinement checker accepts all of these. They are:
- **Wrappers in `dragon.rs`** (`…__VeriFast_wrapper`): each big-number operation of the two Dragon functions (`mul_pow2`, `mul_small`,
  `mul_pow10`, `cmp`, `>=`, `is_zero`, `sub`, `mul_small` followed by `cmp`) and the two comparisons of `Ordering` (`==`, `<`) is a call of a
  one-line function. The refinement checker inlines them, so what is checked is the original sequence of operations.
- **Calls that can panic, on lines of their own** (so that each gets its own `on_unwind` block): in `mul_digits`, `&self.digits()` is written
  `&{ self.digits() }` with the block on its own lines; in `mul_pow10`, the argument of each `mul_small` (a `POW10` index) is such a block; in
  `mul_inner`, `ret[i + j]` is read into a local before `full_mul_add`; in `digits`, the slice is bound to a local before it is returned.
  The blocks keep the original order of the operations (a `let` before the call would not). `mul_digits` and `digits` name their lifetimes.
- **Fresh references:** `&*(x as *const T)` makes a new shared reference from an existing one, so that the proof can give it its own lifetime: in
  `div_rem_upto_16` (eight), `cmp_mul_small__VeriFast_wrapper` (one), the two Grisu wrappers (two each), Dragon's `format_shortest` (three) and
  `format_exact` (two), and the four `to_*_str` functions (one each).
- **`unsafe fn`:** `round_and_weed` (see "What is not proved").
- **`rposition__VeriFast_wrapper` is `unsafe`** (`mod.rs`, the search of `round_up` in a function of its own): its contract asks that the
  closure be one whose body VeriFast verifies, which its type does not promise. `round_up` calls it in an `unsafe { }` block with its own
  closure, which is such a closure. The refinement checker inlines the wrapper.
- **`determine_sign` is safe, as in the original,** with a `safety_proof`. Its type gives it a share of a `FullDecoded` for the lifetime of
  `decoded`. `FullDecoded` is an enum whose fields are integers, bool and the struct `Decoded` with only public integer and bool fields, so
  VeriFast defines its share (VeriFast change "enum-share"): `exists v. [_]frac_borrow(k, *decoded |-> v) &*& [_]own(v)`. The proof opens
  that read for the call (`open_frac_borrow` with the part of the lifetime token that the type gives) and closes it again after it. Its
  four calls in the `to_*_str` functions have no `unsafe { }` any more, as in the original.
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
- VeriFast reports 0 errors, that 1 function is NOT VERIFIED (`-trust_fn`), and that it verified each of the 12, none of which is trusted,
  and each of the helpers that `verify.sh` names (none may be skipped for want of a contract);
- in a second run, each function named in `panic_fns.txt` is verified also on the paths after a panic (see below);
- the refinement checker finds no errors, with debug assertions on and off, in two steps (`original/` to `original-directives/` to `verified/`);
- the proof has no `assume` statement and no assumed function body.

The options for VeriFast: `-skip_specless_fns` (functions without a contract aren't verified), `-ignore_unwind_paths` (paths after a panic aren't
checked), `-wrapping_arithmetic` (assumption 3), `-track_raw_ref_mut` (assumption 4), `-allow_dead_code` (the disabled `debug_assert!`s), and
`-trust_fn` for the 1 helper (assumption 1). The proof is for aarch64 with `-C target-feature=-neon`.

**Second run: the paths after a panic.** The first run is unchanged. A second one checks, one function at a time (`-focus`), each function named
in `panic_fns.txt` (its full name, as VeriFast prints it) with the same options except `-ignore_unwind_paths`: so every path after a panic in
that function is checked too, and its contract says what holds if it panics (`on_unwind_ens`). It runs with `-wrapping_arithmetic` and
`-C overflow-checks=off` (assumption 3), and `verify.sh` checks that VeriFast's success message says so. The other functions don't pass this
run yet. If `panic_fns.txt` is empty, the second run is skipped. model-checking/verify-rust-std#850 was the first Ch28 entry to check the
paths after a panic, also with wrapping arithmetic allowed there (its own VeriFast change, written differently from ours), and the first to
check Dragon's `format_shortest` and `format_exact` there.

| Module | Functions verified also on the paths after a panic |
|---|---|
| `bignum.rs` | `full_mul_add` (all four digit types; cannot panic); `digits`, `mul_digits` and its `mul_inner`, each for `Big64x20` and `Big8x3`: `digits` panics only at its index and gives the tokens back, `mul_inner` says what its loops hold, `mul_digits` closes the borrow of `*self` again and gives it up (one `on_unwind` block for each call); `from_small`, `from_u64`, `clone`, `mul_small`, `mul_pow2` and `Ord::cmp`, each for `Big64x20` and `Big8x3`; `from_u64` and `mul_pow2` say what their loops hold after a panic (G1, `on_unwind_ens` on a loop specification); `mul_small` gives back its open borrow, `Ord::cmp` what it has lent (its safety proof ends it); `from_small` and `clone` cannot panic; `div_rem_small`, for both: after a panic (`assert!(other > 0)`, `&mut self.base[..sz]`, or `full_div_rem` in its loop, which its loop specification's `on_unwind_ens` covers) an `on_unwind` block closes the borrow of `*self` again, and it gives back the lifetime token; `full_div_rem` of `FullOps` for `u8`, `u16`, `u32` and `u64`: panics only on a division by zero (`other == 0`) |
| `diy_float.rs` | `Fp::mul`, `Fp::normalize`: cannot panic |
| `flt2dec/estimator.rs` | `estimate_scaling_factor`: cannot panic |
| `flt2dec/mod.rs` | `determine_sign`, `estimate_max_buf_len`: cannot panic; `digits_to_dec_str` and `digits_to_exp_str` (two of the 12): say what is held at each panic, and their safety proofs give the caller back what its types promise; `to_shortest_str`, `to_shortest_exp_str`, `to_exact_exp_str` and `to_exact_fixed_str` (four of the 12): after a panic they give back the thread token and the lifetime token of `'a`, ending what they hold with `on_unwind` blocks (T5), except where they write `parts` themselves: there they say what is held (`tos_at`), and their safety proofs end it (`tos_recover`) |
| `strategy/dragon.rs` | `mul_pow10` and its wrapper: after a panic `mul_pow10` closes the borrow of `*x` again and gives it up, and the wrapper gives `*x` back; `order_eq` and `order_lt` wrappers: cannot panic; `div_rem_upto_16`, and the `mul_pow2` and `mul_small` wrappers: say what is held after a panic; the `cmp` and `cmp_mul_small` wrappers: give back the thread token and their lifetime token (and `cmp_mul_small` its `*y`), ending their loans in `on_unwind` blocks (T5); `format_shortest` (one of the 12): gives back the thread token and the lifetime tokens of `'a` and of `d`'s share, with an `on_unwind` block at each of its 39 places that can panic (they end the loans and lifetimes open there, close `buf`'s borrow again and split the local big numbers into their fields, as VeriFast frees a local); `div_2pow10`: gives back the thread token and the lifetime token, as `div_rem_small` does (its loop says the same in its `on_unwind_ens`); `format_exact` (one of the 12): the same as `format_shortest`, with 32 `on_unwind` blocks, and an `on_unwind_ens` on each of its six blocks with a contract (see "Dragon's `format_exact`" below) |
| `strategy/grisu.rs` | `max_pow10_no_more_than`: cannot panic; `cached_power`: panics only at its table's bounds check, and gives the thread token back; `format_shortest_opt` and `format_exact_opt` (two of the 12), with their safety proofs; `round_and_weed` (panics only on an empty buffer) and `possibly_round`, each checked together with the function it is nested in; `format_shortest` and `format_exact` (two of the 12): after a panic in Dragon's fallback, what Dragon gives back; after one in `format_shortest_opt` or `format_exact_opt`, what that gives back, which its safety proof ends |

Also on the paths after a panic: `is_zero` (with its closure) of both big-number types and the wrapper of `is_zero` (`bignum.rs`,
`dragon.rs`); `round_up` with its closure and `rposition__VeriFast_wrapper` (`flt2dec/mod.rs`).

So 93 functions are verified also on the paths after a panic (`panic_fns.txt`), all 12 of the 12 among them.

For Dragon's `format_shortest`, three lines of code are laid out over two lines (an `assert!` whose condition calls two methods, and two
writes `buf[i] = MaybeUninit::new(..)`), and the final `buf[..i].assume_init_ref()` takes a binding first, as the argument of `round_up`
already did: an `on_unwind` block covers the one call, `assert!` or index on its next line. The code is otherwise unchanged; the
refinement checker checks that.

`mul_pow2` and `from_u64` (`bignum.rs`) can panic at an index inside a loop with a `req`/`ens` spec. Their loop specifications now also say
what the loop holds if it panics (`on_unwind_ens`, G1 in "The changed VeriFast"), so both are verified in this run, for both big-number
types. The second-run results of `mul_pow2__VeriFast_wrapper`, of Dragon's `format_shortest` and of Grisu's `format_shortest` used to rest
on their unchecked `on_unwind_ens`; they no longer do.

**Dragon's `format_exact`.** Its proof splits the body into blocks with a `req`/`ens` contract (written as a `loop` that ends in
`break`), to keep VeriFast's time down. Inside them are calls that can panic (`mul_pow10`, `div_2pow10`, `add`, `ge`, `sub`, `mul_small`,
`round_up`, the `mul_pow2` and `cmp_mul_small` wrappers, `&mut buf[..]`). Each of these blocks says in an `on_unwind_ens` clause (G1) what
it gives back if a panic leaves it: the thread token, the lifetime token of `'a` (the `on_unwind` blocks inside close `buf`'s borrow
again) and the big numbers in the form in which VeriFast frees a local. The four blocks of the digit loop and the last block also take
`buf`'s open borrow and its digits in their `req` and `ens`, so that their `on_unwind` blocks can close it. As in `format_shortest`, two
`assert!`s and the write `buf[i] = MaybeUninit::new(..)` are laid out over two lines; the index of that write can fail, since
`(k - limit) as usize` wraps when `k - limit` overflows `i16`. The last block is told that `len <= buf.len()` (a ghost `open`/`close` of the
digits' predicate before it shows that). The code is otherwise unchanged; the refinement checker checks that.

`div_rem_small` (`bignum.rs`) takes the range of its digits in a binding first (`let digits = &mut self.base[..sz]; for a in
digits.iter_mut().rev()`), so that the `on_unwind` block of the index is for that one call. The refinement checker accepts it.

**Negative tests.** `../flt2dec-negative/` holds 115 planted faults, each a patch to `verified/`. Of these, 60 are for the helpers verified on 24 Dec (`is_zero`, `mul_pow10` with `mul_digits`, `mul_inner`, `digits`, `full_mul_add`; `round_up`; `decode` with what it calls; `../flt2dec-negative/README.md` lists them). The others: 24 false postconditions (one for each of
the 12 functions and for 12 verified helpers) and 18 changed bodies, checked with the options of the first run; and 10 for the second run
(field `Run: panic`, checked without `-ignore_unwind_paths`): a false `on_unwind_ens` and a planted fault on the paths after a panic for
each of `full_div_rem`, `div_rem_small`, `div_2pow10`, Dragon's `format_exact` and Grisu's `format_exact`. Of those five planted
faults, one is in the code (`full_div_rem` divides by `rhs - 1`); the other four change only the proof steps on a panic path, so their
refusal shows that the path is reached and its steps are checked, not that a code fault is caught. And 3 break the safety proof of
`determine_sign`: it keeps the read of `*decoded` (no lifetime token back), it assumes the variant, and it reads with the whole lifetime
token. Its `verify.sh` checks that each
one is refused: by VeriFast, or, for the four that change only what the code computes, by the refinement checker. All 115 are to be refused on
this VeriFast.

## The changed VeriFast
Release 26.10 cannot check these files. The patch adds what is missing, and repairs soundness bugs that we found on the way. It has not been
reviewed by VeriFast's maintainers; we offered the changes to them in verifast/verifast#1073. **Whoever accepts this proof also relies on the patch.**

| Part of VeriFast | Lines added | What changes |
|---|---|---|
| `bin/rust` (specifications, trusted) | 3575 | Contracts of library functions, and rules about Rust's types |
| `src/rust_frontend/vf_mir_exporter`, `vf_mir` | 8959 | Reads more of rustc's output (including the value of an immutable `static`, the `Copy` types of a body, float constants), and refuses programs on which VeriFast would be unsound |
| `src/rust_frontend/vf_mir_translator` | 5025 | `str`, associated types, contracts on trait methods, loops, references into enum variants, `-track_raw_ref_mut`, drops and loops on the paths after a panic, reads of a `static`, `on_unwind` blocks, `on_unwind_ens` on loop specifications, floats, closures with lifetimes |
| `src/refinement_checker` | 2250 | Accepts that private functions become `unsafe`, and compares more than 26.10 does |
| the rest of `src` | 3875 | Support for the above in the verifier (`-trust_fn`, `-wrapping_arithmetic`, safety proofs for both runs), and soundness repairs |

- **The change to closures.** A verified closure can now read through a shared reference to a `bool`, `char` or integer, which the proof of
  `mul_pow2` needs. A closure whose signature mentions a lifetime can no longer be passed or called. We checked this with two rounds of attacks:
  the first found a use-after-free, which the second commit closes; the second found none. VeriFast's maintainers have not reviewed it.
- **Closures with lifetimes, held per calling body.** A closure whose signature mentions a lifetime may be passed to a std function whose
  contract VeriFast has (`all`, `rposition`), and to a `__VeriFast_wrapper` whose body only hands its arguments on to std calls (a
  "passthrough wrapper", which the refinement checker inlines); the caller must hold a part of each such lifetime's token for the whole
  call. Which lifetimes a call holds is looked up by the calling function and the call's location, so two macro instances at one location
  no longer share an entry (a soundness repair, after an attack). `all` and `rposition` take only a closure whose body VeriFast verifies
  (a soundness repair, after an attack: a type of the program that implements `FnMut` could otherwise prove false). `is_zero` and
  `round_up` need it.
- **The change to reborrows.** For a reborrow of an immutable parameter (`&*x`, for `x: &T`), VeriFast now uses the existing `create_ref`
  contract when the proof has run `precreate_ref` on it, and otherwise the old one. It adds no specification. The proofs of `order_eq` and
  `order_lt` need it. We checked it with one round of attacks, which found no unsound program. VeriFast's maintainers have not reviewed it.
- **Three changes for the paths after a panic.** A loop spec is accepted in a `for` or `while` loop that has something to drop after a panic; a
  struct's own `drop` contract is used also when the paths after a panic are checked; and (a soundness repair) the generic drop of a value now
  returns or unwinds, so a function that drops a value whose drop can panic can no longer claim `on_unwind_ens false`. They add no specification.
  With `-ignore_unwind_paths` (the first run) nothing changes.
- **The share of a plain enum (enum-share, VeriFast commit `b5de52af86b7062f6fd330cdccbd24c816ad7ca3`, in the patch).** For an enum of the
  crate without parameters, `Freeze`, whose fields are bool, char, integers, raw pointers or structs of the
  crate that have fields, only public ones of these kinds, and no own or share defined by the program, VeriFast defines the share, which was abstract:
  `pred E_share(k, t, l) = exists::<E>(?v) &*& [_]frac_borrow(k, mk_points_to::<E>(l, v)) &*& [_](<E>.own)(t, v);`. This is trusted text (a
  definition: that it is what the general lemmas that make shares give for such an enum). `determine_sign`'s safety proof needs it.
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
  `iter().cloned().rev()` on a slice of `u64` or `u8`, with `cmp` of two of those; `iter_mut()`, `rev()` and the reversed iterator's
  `next`; and `Iterator::all` and `rposition` on a slice iterator, `fill` on a `[u8]` and `IndexMut` for `start..` on slices, for `is_zero`
  and `round_up` (assumption 2; approved by Tony 2026-12-25).
- **`on_unwind_ens` on a loop specification (G1).** A loop with a `req`/`ens` specification may also say what holds if its body panics;
  the clause is checked on each path out of the loop after a panic, and the function's own `on_unwind_ens` is then checked from it. `from_u64`
  and `mul_pow2` use it (four loops), which is how they join the second run. It adds no specification. It came with a repair of an older
  bug (G426, also on the path after a panic): in a loop with a `req`/`ens` specification, `old_x` after the loop could name a stale value.
- **Evidence that a slice is alive** (trusted, assumption 2). `[T]::iter`, `[T]::is_empty`, and `Index` for `..end` and `start..` on slices
  ask for read permission for the slice's elements or for the slice's share with a part of the lifetime's token (`slice_alive`,
  `whole_slice`), so that they can no longer be called on freed memory. Both are stated on the slice's element pointer and length. The proof
  shows them with a few ghost lines (`show_whole_slice`, `lend_shared_alive`/`return_shared_alive` in `lib.rs`, `slice_alive_lend`/
  `slice_alive_unlend` in `bignum.rs`).
- **A shared reborrow of a slice or a `str` needs evidence that the memory is there** (reborrow-req, trusted; approved by Tony 2026-12-24).
  This replaces release 26.10's `req true; // TODO` (assumption 5). The evidence is any of these:
  - a part of the memory that covers the slice's bytes, with the same provenance;
  - `slice_alive`, `whole_slice` or `elems_or_empty`;
  - the share with a part of its lifetime's token;
  - for a type in which no UnsafeCell can be, `ref_initialized`.

  The verifier picks the contract by what the proof holds. It also changes two library contracts:
  - `slice_assume_init_ref` now states that its result is the same pointer;
  - `Searcher::haystack` now gives the share of its result.

  The proof needs no change for it.
- **What is checked.** `build-verifast.sh` fetches the commit of release 26.10 from VeriFast's own repository, applies the patch, and stops unless
  the result has the expected Git tree hash. The other downloads are pinned by SHA-256 or by Git commit.
- **Where it comes from.** The patched `src` and `bin` are those of commit `7c2ae7d225c740a1221a792b44a4fd5f3b05a544` of
  https://github.com/tonygair/verifast (branch `ch28-followup-v2-2026-12-25`), which has the history and the tests. Nothing is downloaded from there.
  That commit is `27fa7ef07413f6e910263d27955a2e4da5abe7d4` (branch `ch28-reborrow-req-repin-2026-12-24`) plus, in one commit, the contracts
  of `all` and `rposition` on a slice iterator (verified closures only), `fill` on `[u8]` and `IndexMut` for `start..` on slices (approved by
  Tony 2026-12-25), with closures with lifetimes (above) and their tests, taken from branch `ch28-stack-2026-12-24`. `27fa7ef0` is
  `0a472c5e3d8fe9f2f1d7d325354e060e24c6fabb` (branch `ch28-release-2026-12-24`) plus reborrow-req (above), and `0a472c5e` is
  `cfc70522b68a5155a90811ee84c145078d2c7eb1` (branch `merged-oldx-2026-12-18`) plus the 24 Dec changes approved for Ch28:
  the contracts for `>=`, `zip` and `carrying_add` (H2-H4) with the reader change, `enumerate` and `carrying_mul_add` (H5, H6), and f16, f32
  and f64 values with their specs (F1, D1, D2, C1, K1, RC1); the share of a plain enum (enum-share); the overflow checks of the build (cfg-overflow); and a repair: an enum with a
  float field no longer crashes VeriFast; and a soundness repair of the storage of locals (local-outlives): a local's memory ends at its StorageDead (the end of its block, also when a panic leaves a pass of a requires/ensures loop) and begins anew at its StorageLive, so no pointer or reference to it can be used after its block. Three loop annotations in `dragon.rs` lost the words that claimed the memory of a local of the loop's body. `cfc70522` is `3df56d8f` (branch `merged-2026-12-18`) plus a soundness repair of requires/ensures
  loops: a loop's `old_x` values no longer
  reach past the loop (normal exit, back edge, panic), and the loop body may not assign them. The proof passes unchanged on it.
  `3df56d8f` holds every change above, on top
  of `204888d5`, together with the soundness repairs and library contracts made since for other proofs (among them the stricter slice and
  `str` contracts, and `UnsafeCell` and `ManuallyDrop` as types of their own). Its last two commits state `slice_alive` and `whole_slice` on
  the element pointer and length (trusted text only; no code changed). Nothing is downloaded from there.

The idea of building a patched VeriFast inside a solution comes from model-checking/verify-rust-std#828. Once a release has these changes, the proof
can be called from `check-verifast-proofs.sh`, and the patch, the build script and the workflow can go.
