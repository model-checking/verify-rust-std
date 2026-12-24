# Verifying the Dragon additions in core

The existing [Kani workflow](../../.github/workflows/kani.yml) checks pushes
touching library, pull requests targeting main and merge groups. Its
[runner](../../scripts/run-kani.sh) lists Kani proofs in the standard library,
partitions the discovered names, then runs verify-std on those names.
These tests live under library/core and need no separate Python job or
workflow permission changes. GitHub Actions must be enabled in the fork.

From the repository root on a configured Kani build host, use the project's
[pinned commit](../../tool_config/kani-version.toml) and run

    scripts/run-kani.sh --kani-args \
      --harness 'num::imp::flt2dec::strategy::dragon::capacity::' \
      --harness 'num::imp::flt2dec::strategy::dragon::path::' \
      --harness 'num::imp::flt2dec::strategy::dragon::verification::' \
      --harness 'num::imp::bignum::dragon_add::' \
      --jobs 2 --output-format terse

## Proof boundary

This supplementary study is independent of the [formatting safety
proof](FORMATTING.md). At each of the three [addition sites](../../library/core/src/num/imp/flt2dec/strategy/dragon.rs),
Kani builds with induction off compute a separate sum for `check_sum`.
The comparison still computes its own sum. The operands are unchanged
and `Big::add` is deterministic, so the two sums are equal. Within the
decoder envelope, `check_sum` checks the stored length and the high part
at the exponent-dependent cut. This group uses no arithmetic, comparison,
control-flow or buffer stubs.

| Check | Symbolic domain and property |
|---|---|
| [capacity](../../library/core/src/num/imp/flt2dec/strategy/dragon/capacity.rs) | Calls the real exponent estimator. Checks the induction in [KANI.md](KANI.md), including the carry bound and retained prefixes. |
| [bounded_add](../../library/core/src/num/imp/dragon_add.rs) | Actual addition on independent arbitrary initialized digit arrays with zero inactive tails, varying stored lengths up to the global bound, and sum of high parts at most 52. Checks capacity, length growth and the possible one-bit carry across the cut. |
| bounded_rescale | Actual multiply by ten on arbitrary such prefixes with high part at most four. Checks length and both endpoints of the high-part interval. |
| [shortest_sites](../../library/core/src/num/imp/flt2dec/strategy/dragon/verification.rs) | Calls format_shortest for mantissas 15 and 19, exponent -4, both tie modes and unit margins. Exercises initial addition, fixup and the loop including a second iteration. |
| exact_site | Calls format_exact for mantissa 15 with exponent -4 and unit margins, buffer lengths 0, 1 and 2 and limit -1. Exercises the actual division followed by addition, including a zero quotient. |
| exact_long | Forces repeated division before addition with a 10-byte buffer and scale 2^35. The resulting quotient one makes the comparison an equality. |
| quotient_digit | Calls div_rem_upto_16 with a positive one-limb scale up to Digit::MAX / 10 and arbitrary mantissa below ten times that scale. Proves digit < 10 and remainder < scale in that domain. |
| [synthetic_path](../../library/core/src/num/imp/flt2dec/strategy/dragon/path.rs) and last_bit | Check the exceptional input with interval arithmetic and with the actual shortest function. The first iteration must continue. At the second addition the upper margin must use 1280 bits and the loop must stop. |

For the global cut U = 2^1074, let h(x) = floor(x/U). The exponent-specific
cut never exceeds U. For nonnegative operands h(a)+h(b) ≤ h(a+b).
The three site bounds of 47, 49 and 52 therefore imply the input inequality
of bounded_add. That proof allows any carry and bounds the stored result
even when the high part is 53. On rescaling, each nonnegative component
of a sum at most S has high part at most four. This is the premise of
bounded_rescale. These implications connect the modular checks, not a
machine-checked refinement of every scaling operation.

The end-to-end checks exercise all three sites on finite input families.
A proof over every float from decode to the final slice, a general multi-limb
digit theorem, and the other Challenge 28 targets remain outside this result.

## Earlier Linux verify-std run at b6354c0

Kani 0.68.0 at a45968896249b9b7b2547fa73a1550a4822883a5, CBMC 6.11.0,
Linux x86-64, two jobs. All 14 harnesses passed locally. Check totals
include unreachable checks as reported by Kani. For example, last_bit
reports 28 unreachable checks and reaches its return cover. These are
verifier timings, excluding compilation. The table records only that earlier Linux run.
The full-width `last_bit` harness also passes in hosted CI on Linux and macOS.

| Harness | Checks (zero failures) | Covers satisfied | Time |
|---|---:|---:|---:|
| bounded_add | 280 | 2/2 | 70.37002s |
| bounded_rescale | 195 | 1/1 | 25.71392s |
| decimal_carry | 9 | 1/1 | 0.35680982s |
| estimator_envelope | 81 | 2/2 | 5.4553413s |
| exact_long | 1520 | 1/1 | 5.8583593s |
| exact_site | 1520 | 3/3 | 31.36534s |
| initial_sites | 7 | 1/1 | 0.13328518s |
| last_bit | 1457 | 1/1 | 470.35132s |
| loop_induction | 115 | 2/2 | 0.5712261s |
| power_certificate | 48 | - | 0.57648975s |
| quotient_digit | 396 | 1/1 | 15.121374s |
| shortest_sites | 1501 | 4/4 | 93.46031s |
| storage | 72 | - | 0.2338432s |
| synthetic_path | 82 | 1/1 | 8.665491s |
