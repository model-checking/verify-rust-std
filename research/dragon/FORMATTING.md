# Formatting safety

Challenge 28 allows unconditional safety or contracts. All twelve functions are
safe Rust with no caller safety preconditions, so there are no `requires` or
`ensures` clauses. The argument covers initialization and reborrowing. It
does not establish numerical correctness, termination or panic freedom.

| Functions | Safety claim |
|---|---|
| `digits_to_dec_str`, `digits_to_exp_str` | Each returned `Part` was written. Each `Copy` is nonempty and its endpoints are readable. The respective maxima are four and six parts. |
| `to_shortest_str`, `to_shortest_exp_str`, `to_exact_exp_str`, `to_exact_fixed_str` | The same checks include zero, infinities and NaNs. The respective maxima are four, five, six and four parts. |
| Dragon `format_shortest`, `format_exact` | Each prefix used for rounding or return is initialized. Exact also checks the tie read and zero fill. |
| Grisu `format_shortest_opt`, `format_exact_opt` | Weeding and rounding use initialized bytes. Every `Some` returns an initialized prefix. `None` exposes no slice. |
| Grisu `format_shortest`, `format_exact` | The result comes from the successful call. Only `None` permits fallback on the same buffer. Exclusivity needs a source argument. |

## Counting stores

[The ghost count](../../library/core/src/num/imp/flt2dec/initialized.rs)
starts at zero even on prefilled storage. After each unchanged digit or carry
store, `check_store` reads the intended slot back and compares it with the
expected byte. Only an adjacent store extends the count. An arbitrary initial
fill can expose a misplaced store. A successful read alone proves nothing.
`require` checks that the requested length fits the count and records the
count. Both checks use `hint::assert_unchecked`. A failure remains a
verification error under `should_panic`.

[Grisu](../../library/core/src/num/imp/flt2dec/strategy/grisu.rs) maintains
`written == i && i <= buf.len()` in all four digit loops. The caller passes
its count to `round_and_weed` and `possibly_round`, including zero on the
early exact call. They check the actual slice length or requested length
on entry. Weeding changes only the last initialized byte. Both strategies'
`round_up` stubs check the slice length against the recorded count.
`check_return` checks returned lengths against that count and capacity,
and checks the original start pointer.

## Dragon induction

[The step harnesses](../../library/core/src/num/imp/flt2dec/strategy/dragon/prefix.rs)
check that the real initial cursor is zero. At an arbitrary boundary
`i`, the induction hypothesis gives `written == i`. A successful digit
store extends the prefix to `i + 1`.

* Shortest assumes only `i <= buf.len()`. At equality the real `buf[i]`
  indexing panics. Continuing checks the new prefix and re-establishes
  the bound. Either stopping test leads to return, possibly after rounding.
  A carry extends the result only after its store succeeds.
* Exact skips the loop for length zero. Otherwise `0..len` yields `i < len`.
  The harness substitutes an arbitrary such index. It checks the next
  boundary on continuation and breaks on the last digit to model exhaustion.
  The completed prefix justifies the odd-tie read when nonempty. Rounding
  can append a carry, even to an empty prefix, if the limit and space permit.
* A zero remainder instead fills `buf[i..len]`. After each real store,
  `zero_cell` checks the address and ASCII zero, then advances the count.
  The last cell runs through iterator exhaustion and returns the checked
  prefix without rounding.

Both `assume(false)` cuts occur only after checking the next step's
precondition. `range_step` checks the successor and exhaustion of `Range`.
`zero_step` checks that `IterMut` yields the first cell and leaves the
adjacent suffix one shorter, or ends on empty input. `exact_digits`
runs the real digit loop without induction for lengths `0..=20`, `exact_zeroes`
lets the real fill start after any digit for lengths `0..=8`, and `zero_suffix`
fills whole buffers of up to 32 bytes. Beyond that, applying
these lemmas to successive iterations is a manual argument using Rust's
`for` desugaring and the semantics of `Range` and `IterMut`.

## Parts and reborrowing

[Part harnesses](../../library/core/src/num/imp/flt2dec/part_proofs.rs)
start each slot at `Copy(b"")` and inspect an arbitrary returned slot.
The source never reads incoming slots and returns exactly the range passed
to `assume_init_ref`. These facts link the sentinel check to the unsafe
operation. The wrappers exercise all bit patterns of f32, f64 and supported
f16. Callback slices can come from separate storage. Only the leading
byte affects layout through an assertion.

[The reborrow harnesses](../../library/core/src/num/imp/flt2dec/strategy/grisu/reborrow.rs)
execute the real casts and matches with modeled callees. Kani checks
pointer identity, capacity, call order, the forwarded exact limit and
result data flow using byte and exponent tags. The model marks the
borrow released on `None`. Kani has no borrow model. Exclusivity follows
from the source and types. The speculative call retains no reference,
`Some` returns immediately and `None` carries no reference into fallback.

## Stubs and assumptions

These are the formatting harnesses' stubs and `kani::assume` calls.
Supplementary tests restrict their own inputs only.

| Stub or assumption | Why the safety argument covers real calls |
|---|---|
| Dragon `mul_pow10`, `div_2pow10`, `mul_pow2` → `shift`, `mul_small` → `mul`, `add` and `sub` → `pair` | They preserve receiver identity. All later observations of discarded arithmetic are independent. |
| Dragon `Ord::cmp` → `cmp`, `is_zero` → `zero`. Grisu `Fp::mul` → `arbitrary_product` | Every ordering, zero test and product is possible, even inconsistent ones. |
| Both Dragon modes and Grisu exact replace `round_up` with `carry` | Safe writes preserve initialization. No later decision reads the changed bytes. Any `Option<u8>` is possible. |
| Dragon `induction` → `enabled`, `start` assumes `i <= bound`, both cuts | The induction above covers every successor. The bound is capacity for shortest and `len - 1` for exact. |
| Dragon `reached` → `cover_shortest` or `cover_exact`, Grisu `carry_store` → `cover_carry` | These hooks only report reachability. |
| `transition` assumes `i <= len <= capacity`. `range_step` assumes `i < len` | These describe a valid prefix and a yielded item. Exhaustion is checked separately. |
| `exact_digits` uses `cmp` → `less`, `is_zero` → `never_zero` and `n <= 20`. `exact_zeroes` uses `less` and `n <= 8`. `zero_suffix` uses `is_zero` → `always_zero` and `n <= 32` | These isolate real iteration and zero filling. The main steps allow all outcomes. |
| `round_up_digits` assumes at most eight trailing nines within the slice and `j < n` | This bounds a supplementary reverse scan and samples any output byte. The carry model has no scan bound. |
| Reborrow replaces both Grisu optional calls with `attempt` / `attempt_exact` and both Dragon calls with `fallback` / `fallback_exact`. `n <= buf.len()`, `i < digits.len()` | Either outcome and any fitting prefix are possible after full writes. Wrappers ignore contents. Any returned byte can be checked. Strategy proofs establish the prefix relation separately. |
| Scratch assumes `n <= MAX` and non-null allocation | A Rust slice already has valid storage. Even empty slices get a pointer. See the size limit below. |
| Part capacity from the required minimum through eight, ordered display bounds, `i < parts.len()` | Entry assertions reject undersized arrays and reversed bounds. Eight exceeds all needs. Extra slots are unused. Every returned slot is eligible. |
| Positive digit lengths, stack lengths through 828, nonempty heap inputs and callback results | Heap checks extend the stack cases. Layout rejects empty or invalid leading bytes. Ordinary callbacks use ones and arbitrary exponents. Fixed mode models empty output at or below the limit. `exact_fixed_any` also allows any length and fill byte. |

On 64-bit targets `--object-bits 12` leaves 51 magnitude bits for a signed
offset. The largest modeled one-past offset is `2^51 - 1` bytes.
Beyond it, `transition` supports the same store argument over full `usize`.
`decimal_lengths` and `exponential_lengths` reduce arbitrary positive lengths
to one or two digits and check real writes on those representatives.
Matching the decimal exponent regions and padding, or the exponential
point, suffix and padding decisions, to the source is manual.

## Panics and build settings

Only Dragon and Grisu `prefix::{shortest, exact}` and each float's
`exact_fixed_any` use `should_panic`. Arbitrary records, arithmetic and
callback results can violate assertions or trigger checked arithmetic
or indexing panics. Ordinary panics are accepted and end the path.
This can hide unexpected panics and leaves later operations unchecked.
Intrinsic, pointer, loop invariant and unwind failures still fail verification.

The seven panicking harnesses also pass with `-C debug-assertions=off`, so
execution past a failed debug assertion is covered. Kani always enables
overflow checks. Without them, continued execution needs a manual argument. Stores and subslices
remain bounds-checked and the cursor advances only after a store.
If `(k - limit)` or `(exp - limit)` wraps to a huge `len`, safe indexing
or slicing panics before any `assume_init` can expose that length. Grisu
can also return `None` earlier. Without the fixed-mode debug assertion,
the zero branch discards the callback digits.

Outside `cfg(kani)`, only four declarations moved before their Grisu loops
(one `plus1rem` and three `r`). Otherwise Kani's loop frame check reports
“Check that r is assignable” or “Check that plus1rem is assignable”.
Optimized core assembly with `-Zlocation-detail=none` is byte-identical
to merge base `04af945` on `aarch64-apple-darwin`,
`x86_64-unknown-linux-gnu` and `i686-unknown-linux-gnu`.

## Results

Check covers separately. A passing harness alone does not establish that
the full-buffer store, last zero, zero return after digits, odd tie or
carry stores were reached.

All 48 harnesses under `num::imp::flt2dec::` and `num::imp::bignum::dragon_add::`
passed in one local run on aarch64 macOS with the pinned Kani 0.68.0 and
CBMC 6.11.0. All 83 covers were satisfied. Times are for verification only.

| Group | Harnesses | Covers | Longest |
|---|---:|---:|---:|
| `part_proofs` | 21 | 25/25 | 4 s |
| `initialized` | 1 | 2/2 | 0.2 s |
| `dragon::prefix` | 8 | 20/20 | 78 s |
| `grisu::prefix` | 2 | 8/8 | 280 s |
| `grisu::reborrow` | 2 | 8/8 | 0.8 s |
| Dragon addition study | 14 | 20/20 | 254 s |

The accepted panic checks, with debug assertions on and off:

| Harness | On | Off |
|---|---:|---:|
| Dragon `shortest` | 11 | 9 |
| Dragon `exact` | 9 | 7 |
| Grisu `shortest` | 40 | 34 |
| Grisu `exact` | 24 | 20 |
| `exact_fixed_any`, each float | 3 | 2 |

[compare.rs](compare.rs) matches the toolchain's strategies on 63,486 f16,
65,279 f32 and 65,502 f64 inputs. This is a native regression, not a proof.

## Negative controls

A control must fail the intended check. An accepted panic alone would
not show that a missing store or an oversized slice was detected.

Each row was applied to a temporary copy. All 54 changes were rejected.

| Change | Count |
|---|---:|
| Write a digit or carry one slot later, write an uninitialized value, or skip the store, at each of the nine stores | 27 |
| Replace the Dragon shortest store with an unchecked one | 1 |
| Shorten the Dragon exact range to 17 or to `len - 1`, or step by two | 3 |
| Start the zero fill late, end it early, cap it at eight, or write uninitialized cells | 4 |
| Extend a slice given to `assume_init_mut` or `assume_init_ref` by one | 10 |
| Pass a length one too large to `possibly_round`, at each of its three calls | 3 |
| Return the whole `Part` array, or skip one `Part` store | 5 |
| Forward the wrong limit to the fallback | 1 |
