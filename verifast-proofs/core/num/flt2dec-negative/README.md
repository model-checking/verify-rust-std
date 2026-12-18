# Challenge 28: negative tests

Each file in `mutants/` is a patch to `../flt2dec/verified/` that breaks the proof or the code. `verify.sh` checks that every one
of them is refused:

- First, the proof without mutants has to pass, with the same VeriFast, the same refinement checker and the same options. Otherwise a
  mutant could fail for a reason of its own.
- A mutant marked `Refused-by: verifast` has to be refused by VeriFast **while it verifies the function named in its header**. A parse
  or type error, or an error in another function, counts as a failure of the test.
- A mutant marked `Refused-by: refinement-checker` has to be refused by the refinement checker. These change what the code computes but
  keep it safe, so VeriFast accepts them. Only the comparison with `original-directives/` catches them.

The options are those of the first run of `../flt2dec/verify.sh` (debug assertions off, `-ignore_unwind_paths`, the same 8 trusted
functions), and step 2 of its refinement check. VeriFast takes about half an hour on the whole crate, so each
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
and six wrappers). There are no mutants of the postconditions after a panic (`on_unwind_ens`): the mutants are checked with the
options of the first run, with `-ignore_unwind_paths`, so those postconditions are not checked here. The second run of
`../flt2dec/verify.sh` (the functions in `panic_fns.txt`) has no negative tests here yet; planted faults in the `on_unwind_ens`
clauses and `on_unwind` blocks of the functions added to it were checked by hand (each refused by the second run).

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
