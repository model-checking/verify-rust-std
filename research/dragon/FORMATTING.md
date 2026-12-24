# Formatting proof obligations

These groups use the same pinned Kani and invocation as [CI.md](CI.md).
Run them individually from the repository root.

    scripts/run-kani.sh --kani-args --harness 'flt2dec::part_proofs::' --jobs 2 --output-format terse
    scripts/run-kani.sh --kani-args --harness 'grisu::reborrow::' --jobs 2 --output-format terse

## Storage model

[The allocation helper](../../library/core/src/num/imp/flt2dec/scratch.rs)
uses a symbolic length and a fresh C allocation in verification builds.
The project passes `--object-bits 12` to CBMC. Reserving the sign bit of
the remaining pointer offset gives a one-past offset of at most 2^51 − 1
on a 64-bit machine. A zero-length slice has a non-null backing pointer.
The bound applies to physical objects in these checks. It is smaller than
Rust's isize::MAX. The length and frontier lemmas use full usize values.
The symbolic heap technique was inspired by
[PR 819](https://github.com/model-checking/verify-rust-std/pull/819).

The backing bytes start with an arbitrary repeated value. Initialization
is proved by the independent count of stores starting from zero. Reading
a byte successfully in this model would not prove it was written.
The strategy code only inspects digit bytes after checking the prefix.
The Part checks instead use an impossible output as a sentinel.

## Constructing parts

[part_proofs.rs](../../library/core/src/num/imp/flt2dec/part_proofs.rs)
checks both digit-layout routines directly and all four public formatting
wrappers on every bit pattern of f32 and f64, plus f16 where supported.
Precision, case, sign mode, callback exponent and ordered display bounds are
symbolic. For finite inputs the actual generic callback supplies a nonempty
slice of length 1 through the heap bound, except where the fixed callback must return
empty. Layout only inspects the first byte in an assertion. The other bytes
are copied by reference. The slice may come from a different allocation
than the scratch space, as the callback type permits.

Every Part slot starts as an empty Copy. No successful layout emits that
variant with an empty payload. A symbolic in-range index checks for holes
and reads the endpoints of each possible Copy. This argument depends on
the source using the incoming slots only as assignment destinations
before the return. It avoids interpreting uninitialized enum bytes.
The stack scratch size is 21 + floor(12 × 1076 / 16) = 828, the maximum scratch
length for the built-in formats. Callback returns are independent of it.
Invalid display bounds, insufficient space and illegal leading bytes
fail safe assertions before the affected unsafe operations. In the
fixed zero branch the callback result is discarded, so only its empty
representative is needed. Extra Part slots are never accessed. The actual assertions about sufficient
scratch space execute. The two lengths harnesses also reduce an arbitrary
positive usize to a representative of one or two bytes with the same
write decisions. For decimal notation those are the three exponent
regions and the padding decision. For exponential notation the decisions
are whether to emit a decimal point, a suffix and padding. The harnesses
check the resulting count and the actual Part writes on representatives.
This reduction relies on the correspondence of those branch predicates
to the source. The two heap checks also execute the layout routines directly up to the object bound.

## Reborrowing the scratch space

[reborrow.rs](../../library/core/src/num/imp/flt2dec/strategy/grisu/reborrow.rs)
executes the two Grisu wrappers including the unsafe cast and both arms of
each match. The strategy callees are modeled only here. A symbolic flag
selects success or failure independently of the length. Both callees write the full buffer and return an independently chosen
prefix from empty through the entire buffer on success. The marker bytes
and exponent tags identify which call supplied the result. The proof
checks address, length, tag and an arbitrary returned byte. The formatters
do not branch on the bytes in either wrapper. A single-threaded phase variable checks
the call order. Only the None arm releases the speculative borrow and
only that state permits fallback. Re-entry while writing or after a slice
has been returned fails a check. These checks make no assumptions about
the outcome based on Decoded.

This is a modular check of pointer validity and data flow. Kani does not
implement the full Rust borrow model. The source-level exclusivity argument
is that the Some arm returns immediately and the None arm retains no
reference from the speculative call. No pointer escapes via the modeled
callees. An initialized prefix on return from the actual strategies
requires an independent argument.

## Local verify-std results

On x86-64 Linux with the [project pin](../../tool_config/kani-version.toml),
the two wrapper harnesses passed with 177 checks and four satisfied covers each.
These are local group runs, separate from any hosted CI run.

## Emission and initialization

    scripts/run-kani.sh --kani-args --harness 'flt2dec::initialized::' \
      --harness 'dragon::prefix::' --harness 'grisu::prefix::' \
      --jobs 1 --output-format terse

[initialized.rs](../../library/core/src/num/imp/flt2dec/initialized.rs)
tracks a lower bound on consecutive initialized bytes. An adjacent
successful store extends the prefix. A write beyond a hole cannot do so.
The transition lemma checks the scalar rule for arbitrary usize lengths
including the empty prefix, a fill, a one-byte extension and a carry.
The concrete strategies use the same rule after the actual assignment.
The ghost counter is independent of the algorithm's cursor. The proof
does not infer initialization from any special digit value.

### Grisu

[Grisu](../../library/core/src/num/imp/flt2dec/strategy/grisu.rs) has two
digit loops in each optional formatter. The loop invariants require that
the cursor equals the number of confirmed stores and is bounded by the
buffer. The unsafe calls are preceded by a check of the requested prefix.
The empty call to possibly_round needs zero bytes. The other calls pass
the length checked at the call site. If rounding appends a byte, its
store updates the counter before the caller increases the length.
The weeding loop retains a reference to a single initialized byte.

The [models](../../library/core/src/num/imp/flt2dec/strategy/grisu/prefix.rs)
allow every Fp product, with independent mantissa and exponent on every
call. This includes products unrelated to the operands. A safe round_up
on an initialized byte slice must leave it initialized. The caller
uses its Option result, which is arbitrary here. No later condition
depends on the bytes changed by round_up.

### Dragon

[The two step harnesses](../../library/core/src/num/imp/flt2dec/strategy/dragon/prefix.rs)
turn on induction only in those harnesses. The ordinary entry cursor
must be zero. They verify a step at any in-range cursor with an initialized
prefix up to that cursor. The next iteration is cut only after checking
the prefix needed there. Zero is among the possible entry indices.
Exits, including the last iteration, proceed through the actual rounding
code. An attempted next store past the end would be a checked indexing
panic before a new prefix could be returned.

The induction models discard big-integer state, preserving receiver
identity. All observations of that state in these paths are independent
arbitrary orderings and zero tests. This permits inconsistent comparisons
as well as the actual orderings. In particular, it puts no limit on how
many times rescaling may happen. It proves no arithmetic postcondition.
The [capacity tests](CI.md) run with induction off and no arithmetic
models. The carry model permits None or any byte. Only the last bit of
a previously written digit is used to decide the exact tie branch.
The zero-fill model writes the requested ASCII zeroes using write_bytes. The helper is checked separately.

The original zero-filling for-loop is in an inline helper. zero_suffix
checks the loop directly for lengths 0 through 32. zero_step checks
the IterMut transition for lengths 0 through the heap bound. The empty input must
yield None. Otherwise the first item is at the start of the slice, the
store on that cell writes ASCII zero, and the remaining slice is adjacent
with length one less. Applying that step successively to the entire suffix
uses the Rust for-loop desugaring and the absence of early exit in this
helper. The direct check alone does not cover longer loops.

### Reading the logs

Only the four digit-loop safety harnesses use should_panic. Their inputs
include invalid Decoded records and the abstract arithmetic can take
paths that violate debug assertions. Kani reports ordinary panic checks
in the log. The prefix obligations use hint::assert_unchecked so a bad
prefix is an intrinsic failure, not an expected panic. Pointer checks,
loop invariants and unwinding checks must also succeed. This distinction
matters when comparing check counts. These runs do not prove panic
freedom, termination or the numerical accuracy of the strategies.

For negative controls in temporary copies, skipping the first digit
store in Dragon shortest and Grisu exact made both proofs fail with
"Rust intrinsic assumption failed". Grisu also failed the loop invariant.
The same controls were repeated on symbolic heap buffers.

The loop-frame technique and distinction between panics and UB draw
on [PR 760](https://github.com/model-checking/verify-rust-std/pull/760).
This approach counts adjacent stores and checks a Dragon induction step
independently of the number of previous iterations. The previous 1280-bit
case remains a separate arithmetic reachability check.

### Native regression comparison

From the repository root with the pinned nightly on Linux, run

    cargo check --manifest-path library/Cargo.toml --locked -p core
    rustc --edition=2024 --extern safety="$(find library/target/debug -name 'libsafety*.so' | head -1)" \
      -O -C debug-assertions=yes research/dragon/compare.rs -o /tmp/compare-flt2dec
    /tmp/compare-flt2dec

[compare.rs](compare.rs) compiles the two strategy source files against
the toolchain's core helpers. It compares the six strategy outputs with
the toolchain's implementations on all 63,486 nonzero finite f16 values
and deterministic samples of 65,279 f32 and 65,502 f64 values. It exercises
exact buffers of lengths 1, 17, 828 and a varying length. These comparisons
are regressions, separate from the Kani proofs.

### Computational limits

Directly unwinding 828 IterMut iterations in the pinned verifier exceeded
12 GiB in CBMC alone. The experiment was stopped before host memory ran
out. No pass is claimed for that monolithic run. The suffix checks above
are the smaller obligations intended for automated verification.

The first fixed-buffer suite used 828 slots for the concrete storage
proofs, with the separate arithmetic checks on lengths unrestricted.
With the project runner on Linux x86-64 all seven prefix and transition
harnesses passed their declared expectations. Four of these deliberately
include panics. The two Dragon harnesses reported 10 and 8 ordinary
failures and the two Grisu harnesses reported 40 and 23, respectively
(shortest then exact). The remaining three reported zero failures.
All 13 reachability checks were satisfied.

### Symbolic heap results

On the same Linux runner the two Dragon steps and the two Grisu optional
formatters each satisfied all three covers, including a result longer
than 828 bytes for Dragon and success with a buffer longer than 828 for
Grisu. Kani reported 10 and 9 ordinary panic checks for Dragon and 40
and 24 for Grisu (shortest then exact). The checks involved assertions,
checked arithmetic or safe indexing. The iterator step reached the
maximum modeled allocation. All 18 Part harnesses passed, with 22
satisfied covers. The two heap layout checks reached that maximum too.

Three changes tested separately from the submitted code were rejected.
Skipping the first store in Dragon shortest or Grisu exact caused an
intrinsic failure. The Grisu change also broke a loop invariant. Marking
the speculative borrow as still returned on the None edge failed the
fallback phase assertion. This last test checks the phase protocol,
not a general implementation of Rust aliasing rules.
