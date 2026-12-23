# Kani checks for the Dragon width argument

Use the standalone [Kani 0.69.0](https://github.com/model-checking/kani/releases/tag/kani-0.69.0)
with CBMC 6.11.0, Python 3 and sha256sum. Run from research/dragon.

    python3 verify.py
    python3 verify.py --full

The first command runs six symbolic lemmas, the synthetic path, a deliberately failing negative
control, and two concrete arithmetic replays. The second also runs the more
expensive instrumented format_shortest harnesses. The driver checks input
source hashes and cover counts. It generates files in a temporary directory.
Use KANI=kani-driver with the standalone release bundle on PATH.

## Lifting the symbolic proof

See [the original argument](README.md) for x, e, k, S, M, P and F. The
[capacity harnesses](../../library/core/src/num/imp/flt2dec/strategy/dragon/capacity.rs) track high parts rather than approximating
a 1280-bit integer by truncation to a machine integer.

1. Let B = max(64, -e, e+55), U = 2^(B-2), h(z) = floor(z/U). The estimator
   harness uses symbolic x in [1, 2^55] and e in [-1076, 970]. It computes
   b and k using the source formula. For each input it checks two inequalities
   on integer exponents. With 10^31 < 2^103 from power_certificate, these imply

       (xF / 2^B)^31 <= 2^109 < 12^31
       ( S / 2^B)^31 <= 2^9   < (5/4)^31

   Here x ≤ 2^b. Taking positive roots yields h(xF) ≤ 47 and h(S) ≤ 4.
   The scale itself is positive even when its high part is zero.
2. The initial shortest sum is xF. If fixup scales it by ten, the comparison
   implies xF ≤ S. For any z, h(10z) = 10h(z) + c where c is in [0,9].
   decimal_carry verifies the carry range for one digit of any width 1..32.
   Start with carry zero and repeat for the low B-2 bits, using a shorter
   final digit when needed. Thus the initial joint sum satisfies h(M+P) ≤ 49.
   In exact mode division only decreases S, so h(quotient + xF) ≤ 4+47+1.
3. loop_induction starts at **any** loop entry with h(M+P) ≤ 49. Subtracting
   a multiple 2^j S from M reduces the high part by 2^j h(S), plus a carry
   in [0,2^j-1] and a low-part borrow of zero or one. The harness allows any
   such nonnegative subtraction or a skip at each of the four tests. Actual
   successful subtractions are included since the comparison prevents
   underflow. The second sum R+P stays below 50U. Continuing requires
   R+P ≤ S, hence h(10(R+P)) ≤ 49. This proves closure for any iteration
   count. The unwind 5 here covers the four subtraction choices, not a
   bound on the number of decimal digits.
4. All the sums are below 64U = 2^(B+4). Their nonnegative operands fit too.
   For the built-in cases the lower margin never exceeds the upper one.
   storage checks the prefix recurrence with symbolic old length and significant
   bit count for both limb widths. The resulting ceiling is 17 or 34 limbs.
   The derivation of that recurrence from bignum.rs, the decoder envelope,
   and the mapping of concrete control flow to these abstractions are manual
   links. No universal Rust memory-safety claim follows from these lemmas.

## Separate synthetic case

The generator reuses [the standalone source extractor](witness.py) on the
pinned tree. The 32-bit case selects 32-bit digits on a 64-bit host.
The replay starts with the first margin and second remainder computed by
Python integers. It calls the original mul_small(10) and add, checks the
top bit and compares **every** result limb to the independent integer sum.
The full harness instead starts from the Decoded input and a 32-byte buffer.
It asserts that the first iteration continues and that the second meets the
original break condition before breaking. The current cover checks the returned length after the
actual addition. Neither harness substitutes the arithmetic helpers.

For in-tree verification with the project runner, see [CI.md](CI.md).
The synthetic exponent lies outside the ordinary input envelope. See
[competitor scope](COVERAGE.md) for the limits of the novelty claim.

## Historical standalone results at 5d644f3

[Standalone transcript](results.txt) records six successful symbolic harnesses
with six satisfied covers, one synthetic path check and two successful arithmetic replays with one
satisfied cover per layout. The one FAILED result is expected only for the
temporary mutant: high × 11 instead of high × 10 violates next ≤ ENTRY.
Kani warns about caller_location and a foreign function and would reject
a reachable instance. The successful checks did not require those constructs.
[Full 64-bit limb run](full64.txt) checks the complete instrumented shortest call from Decoded. Its cover was satisfied after the second addition.

### Independent certificate for the two loop decisions

[path.rs](../../library/core/src/num/imp/flt2dec/strategy/dragon/path.rs) computes the estimator on the witness. With U = 10^383
for this section only, the exact scale ratio is
S/U = (64/100) × (1024/1000)^127. Each of the 127 steps rounds the lower
endpoint down and the upper endpoint up. Kani checks both quotient digits,
the strict inequalities forcing continuation and then exit, and
8S ≤ 110U ≤ R2 + 110U < 16S. Since S = 2^1276 the high bit is necessary
and the sum fits. No path conditions are supplied via kani::assume.
This harness checks the arithmetic path independently of the concrete
Rust replay and the native trace.

### Instrumented Rust results

| Digit layout | Checks failed | Unreachable checks | Second addition cover | Verification time |
|---|---:|---:|---:|---:|
| [20 × 64](full64.txt) | 0 / 1157 | 14 | 1 / 1 | 345 s |
| [40 × 32](full32.txt) | 0 / 1157 | 12 | 1 / 1 | 1398 s |

Both runs reached the bit-length assertion after the actual second loop
addition and returned two digits. Unreachable checks are reported separately
by Kani. Both builds used the same x86-64 host. These are two fixed-input
verification runs, not universal checks of the entire formatting module.
