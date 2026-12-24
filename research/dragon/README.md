# Challenge 28 verification guide

[FORMATTING.md](FORMATTING.md) contains the safety argument and sections
for results and negative controls. It explains the object-size bound, stubs, assumptions
and manual steps. The proof does not establish numerical correctness,
termination or panic freedom.

| Challenge targets | What the harnesses check |
|---|---|
| `digits_to_dec_str`, `digits_to_exp_str` | Every returned part differs from an untouched slot. Each `Copy` is nonempty and its endpoints are readable. |
| `to_shortest_str`, `to_shortest_exp_str`, `to_exact_exp_str`, `to_exact_fixed_str` | The same checks cover primitive float inputs, special values and modeled callback results. |
| Grisu `format_shortest_opt`, `format_exact_opt` | Loop invariants link confirmed stores to the prefixes used by the helpers and returned on success. |
| Grisu `format_shortest`, `format_exact` | With modeled callees, Kani checks pointer identity, call order, limit forwarding and result data flow. Exclusive reuse after `None` follows from the source and types. |
| Dragon `format_shortest`, `format_exact` | Induction checks digit stores, zero fill, rounding, carry and returned prefixes. The exact loop also uses iterator lemmas. |

Run the formatting groups from the repository root with the project toolchain.

    scripts/run-kani.sh --kani-args --harness 'flt2dec::part_proofs::' \
      --harness 'flt2dec::initialized::' --harness 'dragon::prefix::' \
      --harness 'grisu::prefix::' --harness 'grisu::reborrow::' \
      --jobs 1 --output-format terse

## Supplementary arithmetic study

[CI.md](CI.md) covers the three Dragon addition sites and a concrete
1280-bit witness. The formatting proof does not depend on these bounds
or assume that arbitrary `Decoded` records come from primitive floats.

### Dragon addition capacity

For finite nonzero values decoded by the built-in implementations, **17 of 20** 64-bit limbs or **34 of 40** 32-bit limbs suffice at all three additions, including the returned sums. These limb counts are attained by the smallest positive f64 subnormal. Direct calls with arbitrary Decoded records can require all 1280 bits.

This is an arithmetic proof with exhaustive interval checks and Rust regression traces. It assumes the source operations have their stated integer semantics. It does not verify Rust memory safety or discharge the whole challenge. Source revision 04af9455373143089d55ba3c2c5f3eef688a4809. The comparison bound comes from [PR 601](https://github.com/model-checking/verify-rust-std/pull/601) at c81cb216.

### Domain and scaling

In [integer_decode](../../library/core/src/num/imp/traits.rs), the f64 exponent field ranges from 0 through 2046 for finite values. Subtracting 1075 gives -1075 through 971. [decode](../../library/core/src/num/imp/flt2dec/decoder.rs) leaves the subnormal exponent unchanged and decreases normal exponents by one or two. The significand has at most 53 bits before the normal shift. The two-bit shift is used only on the minimum normal significand, 2^52. Even after adding the upper margin, the estimator argument is at most 2^54 + 2. The smaller built-in formats satisfy the same envelope.

Let e range from -1076 through 970 and x from 1 through 2^55. For shortest, x = mant + plus. For exact, x = mant. For b = bit_length(x - 1), the estimator computes k = floor((b + e) × 1292913986 / 2^32). Define

    F = 2^max(e,0) × 10^max(-k,0)
    S = 2^max(-e,0) × 10^max(k,0)

The scaled numerator is xF and the denominator is S. certify.py checks every one of 2047 × 56 exponent and width classes. For fixed e and b, F and S are constant, so the endpoints of the integer interval suffice. In each class |k| < 512, 0 < xF < 10S and 11S - 1 has at most 1080 bits. The checker also compares each class against the exponent-specific bound in PR 601 for both limb widths and validates the Rust power tables.

### Three sites in [dragon.rs](../../library/core/src/num/imp/flt2dec/strategy/dragon.rs)

1. Initial comparison. The first shortest sum is exactly xF. Write M and P for the scaled mantissa and positive upper margin. If the fixup multiplies them by ten, the comparison implies M + P ≤ S before multiplication. Otherwise their sum already lies below 10S. In either case M < 10S and P ≤ 10S at loop entry.
2. Loop comparison. Assume those entry bounds. Greedy subtraction of 8S, 4S, 2S and S leaves a remainder R in [0,S), since M < 16S. Thus R + P ≤ 11S - 1. If the loop continues, the upward test failed, implying R + P ≤ S for either tie policy. The next M = 10R is below 10S and the next P = 10P is at most 10S. This closes the induction without limiting the iteration count. The lower margin is at most the upper one for built-in decodes and follows the same multiplications.
3. Exact comparison. Repeated division on a copy of S gives floor(S / (2 × 10^length)), at most floor(S/2) even for an empty buffer. The exact sum is at most xF + floor(S/2), below 11S. No further Big::add occurs in exact mode.

### Why this bounds stored size

In [bignum.rs](../../library/core/src/num/imp/bignum.rs), positive initial values have minimal prefixes and zero inactive digits. During power scaling, each factor is positive. For two normalized inputs of lengths a and b, the highest nonzero schoolbook row reaches a+b-1 limbs, with a possible last carry exactly when the product needs a+b. No partial row exceeds the final product. Whole-limb shifts extend the prefix by the shift count in limbs, and a partial shift appends only for a nonzero high carry. Thus initial scaling stays normalized.

Subtraction retains the larger prefix, division keeps the dividend prefix, and cloning preserves size. These operations may leave high zeros. Small multiplication and addition extend an existing prefix only when a nonzero carry needs the extra limb. The intermediate multiples through 8S and the rescaling transient through 10S fit the same bound. Consequently no stored prefix grows beyond the maximum of earlier sizes and the current numerical requirement. The trace also illustrates this distinction in exact mode.

### Reproduction

From this directory run the following with Python 3 and rustc 1.91.1 on PATH.

    sha256sum -c sources.sha256
    python3 certify.py
    python3 witness.py > /tmp/dragon-trace
    diff -u trace.txt /tmp/dragon-trace

The standalone probe extracts the source functions, adds an operand trace to add, selects either digit layout on a 64-bit host and omits internal metadata and UseCloned. It enables unstable helpers only for the trace crate via RUSTC_BOOTSTRAP=trace. This is not a native 32-bit build. Each pair is stored limb count followed by significant bit count.

### Counterexamples to generalizing the bound

All rows use minus = 1, inclusive = true and a 32-byte buffer. The synthetic records satisfy the entry assertions but do not come from the built-in float decoders.

| mant | plus | exp | Observation |
|---:|---:|---:|---|
|2|1|-1075|Smallest positive f64 subnormal, both layouts reach the stated limb bound|
|2|1|1250|Both initial shortest and exact additions use full storage|
|7|2|-1215|64-bit layout first needs limb 20 at the second loop addition|
|26|5|-1247|32-bit layout first needs limb 40 at the second loop addition|
|15|11|-1276|Second loop addition reads a 1280-bit upper margin in both layouts|

In the last case k = -383 and S = 2^1276. The initial comparison leaves the margin unchanged. The first remainder and margin pass both continuation tests. Multiplication by ten then gives P = 11 × 10^384, between 2^1279 and 2^1280. The addition succeeds. Requiring full width does not imply overflow or undefined behavior.

See [Kani proof and reproduction](KANI.md) and the [comparison of eight PRs](COVERAGE.md).
