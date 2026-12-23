# Formatting proof obligations

These groups use the same pinned Kani and invocation as [CI.md](CI.md).
Run them individually from the repository root.

    scripts/run-kani.sh --kani-args --harness 'flt2dec::part_proofs::' --jobs 2 --output-format terse
    scripts/run-kani.sh --kani-args --harness 'grisu::reborrow::' --jobs 2 --output-format terse

## Constructing parts

[part_proofs.rs](../../library/core/src/num/imp/flt2dec/part_proofs.rs)
checks both digit-layout routines directly and all four public formatting
wrappers on every bit pattern of f32 and f64, plus f16 where supported.
Precision, case, sign mode, callback exponent and ordered display bounds are
symbolic. For finite inputs the actual generic callback supplies a nonempty
slice of length 1 through 828, except where the fixed callback must return
empty. Layout only inspects the first byte in an assertion. The other bytes
are copied by reference. The slice may come from a different allocation
than the scratch space, as the callback type permits.

Every Part slot starts as an empty Copy. No successful layout emits that
variant with an empty payload. A symbolic in-range index checks for holes
and reads the endpoints of each possible Copy. This argument depends on
the source using the incoming slots only as assignment destinations
before the return. It avoids interpreting uninitialized enum bytes.
The input bound is 21 + floor(12 × 1076 / 16) = 828, the maximum scratch
length for the built-in formats. The actual assertions about sufficient
scratch space execute. Larger arbitrary callback returns and trailing
unused slots are outside this finite model.

## Reborrowing the scratch space

[reborrow.rs](../../library/core/src/num/imp/flt2dec/strategy/grisu/reborrow.rs)
executes the two Grisu wrappers including the unsafe cast and both arms of
each match. The strategy callees are modeled only here. A symbolic flag
selects success or failure independently of the length. Both calls may
write any prefix from empty through the entire buffer. The marker bytes
and exponent tags identify which call supplied the result. The proof
checks address, length, tag and an arbitrary returned byte. The formatters
do not branch on the bytes in either wrapper. Reusing the input flag
for dispatch avoids a global counter.

This is a modular check of pointer validity and data flow. Kani does not
implement the full Rust borrow model. The source-level exclusivity argument
is that the Some arm returns immediately and the None arm retains no
reference from the speculative call. No pointer escapes via the modeled
callees. An initialized prefix on return from the actual strategies
requires an independent argument.

## Local verify-std results

On x86-64 Linux with the [project pin](../../tool_config/kani-version.toml),
all 14 layout harnesses passed, each reaching its last-slot cover. The two
wrapper harnesses passed with 128 checks and four satisfied covers each.
These are local group runs, separate from any hosted CI run.
