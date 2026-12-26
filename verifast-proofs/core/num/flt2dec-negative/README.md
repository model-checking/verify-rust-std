# Challenge 28: negative tests

Each file in `mutants/` is a patch to `../flt2dec/verified/` that breaks the proof or the code. `verify.sh` checks that every one
of them is refused:

- First, the proof without mutants has to pass, with the same VeriFast, the same refinement checker and the same options. Otherwise a
  mutant could fail for a reason of its own.
- A mutant marked `Refused-by: verifast` has to be refused by VeriFast **while it verifies the function named in its header**. A parse
  or type error, or an error in another function, counts as a failure of the test.
- A mutant marked `Refused-by: refinement-checker` has to be refused by the refinement checker. These change what the code computes but
  keep it safe, so VeriFast accepts them. Only the comparison with `original-directives/` catches them.

The options are those of the first run of `../flt2dec/verify.sh` (debug assertions off, `-ignore_unwind_paths`, the same trusted
function, `Fp::normalize_to`), and step 2 of its refinement check. A mutant with the field `Run: panic` is checked with the options of the second run
instead (the same, without `-ignore_unwind_paths`: the paths after a panic are checked). VeriFast takes about half an hour on the whole crate, so each
VeriFast mutant is checked with `-focus` on the function it changes, given in the patch's `Focus` field. Every mutation replaces one
line by one line, so that line is the first line of the function both with and without the mutant. Each function is first verified
without mutants, with the same `-focus`.

Like `../flt2dec/verify.sh`, this needs the changed VeriFast that `../flt2dec/README.md` names, so it is run by
`.github/workflows/verifast-challenge-28.yml`, not by `check-verifast-proofs-negative.sh`. With release 26.10, every mutant would fail,
but for the wrong reason. The workflow runs the mutants of dragon's `format_exact`, which takes most of VeriFast's time, in a job
of their own (`bash verify.sh '?-dragon-exact*'`; the other job sets `SKIP='?-dragon-exact*'`).

## The mutants

**`P-*` (24): a false postcondition.** The postcondition of the function also says `1 == 2`. A proof that still passed would prove
nothing. One for each of the 12 functions of the challenge, and for the 12 helpers that are verified with them (`determine_sign`,
`estimate_max_buf_len`, Grisu's `max_pow10_no_more_than`, `round_and_weed` and `possibly_round`, and Dragon's `div_rem_upto_16`
and six wrappers).

**`U-*` (5) and `W-*` (5): the second run (`Run: panic`).** A `U-` mutant makes a postcondition after a panic (`on_unwind_ens`)
false; a `W-` mutant plants a fault on the paths after a panic. One of each for `full_div_rem`, `div_rem_small`, `div_2pow10`,
Dragon's `format_exact` and Grisu's `format_exact`, the functions added to `panic_fns.txt` on 23 Dec. All are refused by VeriFast.
- `U-full-div-rem`: says the divisor is not 0 after a panic (the panic is a division by zero).
- `U-div-rem-small`, `U-dragon-div-2pow10`, `U-dragon-exact`, `U-grisu-exact`: the `on_unwind_ens` also says `1 == 2`.
- `W-full-div-rem-divisor`: divides by `rhs - 1`, so it panics when the divisor is 1, which its `on_unwind_ens` does not allow.
- `W-div-rem-small-assert`: after a panic at `assert!(other > 0)`, drops the lifetime token that it has to give back.
- `W-dragon-div-2pow10-loop`: its loop claims to keep the borrow of `*x` after a panic in `div_rem_small`, which gives it up.
- `W-dragon-exact-lent`: after a panic in the first `>=` of the digit loop, `scale8` is still lent.
- `W-grisu-exact-site`: marks a panic in the Dragon fallback as one in `format_exact_opt`.
The `on_unwind_ens` clauses and `on_unwind` blocks of the functions added to `panic_fns.txt` before 23 Dec were checked by hand
with planted faults (each refused by the second run); they have no mutants here yet.

**`S-*` (3): a broken safety proof** (24 Dec) of `determine_sign`, which is safe again. VeriFast checks a safety proof before the body
(its log says "Function prototype implementation check"); `verify.sh` counts that as verifying the function.
- `S-determine-sign-keep-read`: it keeps the read of `*decoded` instead of closing the fractured borrow, so the lifetime token is not given back.
- `S-determine-sign-variant`: it assumes that the shared `FullDecoded` is `Nan`, which the type does not promise.
- `S-determine-sign-whole-token`: it reads `*decoded` with the whole lifetime token, where the type gives only a part.

**`M-*` (18): a mutated body.**
- `M-dec-str-uninit`: digits_to_dec_str hands out 4 parts where it wrote 3: the 4th is uninitialized. Refused by VeriFast.
- `M-exp-str-uninit`: digits_to_exp_str hands out one part more than it wrote. Refused by VeriFast.
- `M-to-shortest-str-uninit`: to_shortest_str hands out 3 parts where it wrote 2. Refused by VeriFast.
- `M-to-shortest-exp-str-uninit`: to_shortest_exp_str hands out 2 parts where it wrote 1. Refused by VeriFast.
- `M-to-exact-exp-str-uninit`: to_exact_exp_str hands out 4 parts where it wrote 3. Refused by VeriFast.
- `M-to-exact-fixed-str-uninit`: to_exact_fixed_str hands out 3 parts where it wrote 2. Refused by VeriFast.
- `M-grisu-shortest-no-write`: Grisu format_shortest_opt does not write the digit it counts as written. Refused by VeriFast.
- `M-grisu-shortest-assume-more`: Grisu format_shortest_opt takes one digit more than it wrote as initialized. Refused by VeriFast.
- `M-grisu-exact-no-write`: Grisu format_exact_opt does not write the digit it counts as written. Refused by VeriFast.
- `M-grisu-possibly-round-more`: Grisu possibly_round hands out one digit more than was written. Refused by VeriFast.
- `M-dragon-shortest-no-write`: Dragon format_shortest does not write the digit it counts as written (it writes the old, uninitialized
  byte back). Refused by VeriFast.
- `M-dragon-shortest-more`: Dragon format_shortest hands out one digit more than it wrote. Refused by VeriFast.
- `M-dragon-exact-last`: Dragon format_exact reads the digit after the last one it wrote. Refused by VeriFast.
- `M-dragon-exact-more`: Dragon format_exact hands out one digit more than it wrote. Refused by VeriFast.
- `M-dec-str-comma`: digits_to_dec_str writes a comma for the decimal point: safe, but not the original. Refused by the refinement checker.
- `M-exp-str-sign`: digits_to_exp_str writes E+ for a negative exponent: safe, but not the original. Refused by the refinement checker.
- `M-grisu-digit-off`: Grisu format_shortest_opt writes each digit one too high: safe, but not the original. Refused by the refinement checker.
- `M-dragon-digit-off`: Dragon format_shortest writes each digit one too high: safe, but not the original. Refused by the refinement checker.

Each patch was made from `../flt2dec/verified/` by changing one line and running `diff -u`; its header says what it breaks.

**The helpers verified on 24 Dec** (60 more; each header says what it breaks and which tool refuses it): for `digits`, `mul_digits`,
`mul_inner`, `full_mul_add`, `mul_pow10` and its wrapper, `P-digits`, `P-mul-digits`, `P-mul-inner`, `P-full-mul-add`, `P-dragon-mul-pow10`,
`P-dragon-mul-pow10-wrapper`, `U-digits`, `U-mul-digits`, `U-mul-inner`, `U-dragon-mul-pow10`, `U-dragon-mul-pow10-wrapper` (`Run: panic`) and
`V-full-mul-add`; for `decode` and what it calls, 19 `P-` mutants and 18 `M-` mutants (the `M-` ones keep the code safe and are refused by
the refinement checker); for `is_zero` and its wrapper, `P-bignum-is-zero`, `P-dragon-is-zero`, `W-bignum-is-zero-own` (the iterator
passed to `all` is not owned) and `W-dragon-is-zero-close`; for `round_up` and `rposition__VeriFast_wrapper`, `M-round-up-none`,
`M-rposition-wrapper-some`, `P-round-up-tail-from-i`, `P-round-up-plus-two` (refinement checker), `U-round-up-unwind` (`Run: panic`),
`W-round-up-write-shared` and `W-rposition-wrapper-own`.

So there are 115 mutants: 53 `P-`, 38 `M-`, 11 `U-`, 9 `W-`, 1 `V-`, 3 `S-`.

On 25 Dec, when `is_zero` and `round_up` were added, every patch's hunk line and `Focus` line were set again to these files: each
patch's old text occurs exactly at its stated line, and each `Focus` line is its function's `fn` (or `lem`) line.
