# Challenge 20: negative tests

Each file in `mutants/` is a patch to `../pattern.rs-char-searchers/` (to `verified/` or to `verified-unwind/`) that breaks the proof or
the code. `verify.sh` checks that every one of them is refused, with debug assertions on and with them off:

- First, the proof without mutants has to pass, with the same VeriFast, the same refinement checker and the same options: the
  refinement check, and every declaration that a mutant changes. Otherwise a mutant could fail for a reason of its own.
- A mutant marked `Refused-by: verifast` has to be refused by VeriFast, with the message that starts as its `Expect` field says.
  VeriFast checks only the declaration that the mutant changes (`-focus`, as `../pattern.rs-char-searchers/verify-panics.sh` does),
  so the error is an error in that declaration. Every mutation replaces one line by one line, so the `Focus` line is the same with
  and without the mutant.
- A mutant marked `Refused-by: refinement-checker` has to be refused by the refinement checker. These change what the code computes
  but keep it safe. Only the comparison with `original/` catches them.

The options are those of `../pattern.rs-char-searchers/verify-panics.sh`: paths after a panic included, overflow checks on, and
`-ignore_unwind_paths` only for the eight declarations that it names (their paths after a panic are checked in `verified-unwind/`).
Like that script, this needs the changed VeriFast that `../pattern.rs-char-searchers/README.md` names, so it is run by
`.github/workflows/verifast-challenge-20.yml` and is not called from `check-verifast-proofs-negative.sh`. With release 26.10,
every mutant would fail, but for the wrong reason.

## The mutants

**`P-*` (20): a false postcondition.** The postcondition of the declaration also says `1 == 2`. A proof that still passed would
prove nothing. One for each declaration of the char searchers with a contract and a body in `verified/`: the default methods of
`Searcher` and `ReverseSearcher`, `CharSearcher` (`utf8_size`, `next`, `next_match`, `next_back`, `next_match_back`),
`into_searcher` of `char` and of `MultiCharEqPattern`, `MultiCharEq::matches` of a closure, `MultiCharEqSearcher` (`next`,
`next_back`) and the six methods of `searcher_methods!`.

**`U-*` (11): a false postcondition after a panic.** The same, in `on_unwind_ens`, for each declaration that may panic: in
`verified/` where its paths after a panic are checked there (the four default methods and `matches`), and in `verified-unwind/`
for the six of the eight declarations that are checked there and may panic. A proof that still passed would not reach the paths
after a panic. Declarations that say `on_unwind_ens false` have no such mutant.

**`M-*` (12): a mutated body or contract.**
- `M-char-next-past-end`: CharSearcher::next takes an unchecked slice one byte past the end of its window. Refused by VeriFast.
- `M-char-next-finger-off`: CharSearcher::next moves its finger one byte too far, off a char boundary. Refused by VeriFast.
- `M-char-next-match-byte`: CharSearcher::next_match reads the byte after the needle's last byte, unchecked. Refused by VeriFast.
- `M-char-next-back-past-end`: CharSearcher::next_back takes an unchecked slice one byte past the end of its window. Refused by VeriFast.
- `M-char-next-back-finger-off`: CharSearcher::next_back moves its back finger one byte too far, off a char boundary. Refused by VeriFast.
- `M-char-next-match-back-byte`: CharSearcher::next_match_back reads the byte after the needle's last byte, unchecked. Refused by VeriFast.
- `M-char-next-match-skip`: CharSearcher::next_match goes on one byte too far after a candidate: it can miss a match. Refused by the refinement checker.
- `M-char-next-reject-as-match`: CharSearcher::next calls a match a reject. Refused by the refinement checker.
- `M-fn-matches-cannot-panic`: the closure's `matches` says that it never panics (`on_unwind_ens false`), but the closure may. Refused by VeriFast, on the path after the closure panics.
- `M-fn-matches-state-kept`: the closure's `matches` says that the closure's state is unchanged, but an `FnMut` may change it. Refused by VeriFast.
- `M-fn-matches-no-argument`: the closure's `matches` calls the closure without the ghost step that makes its argument valid. Refused by VeriFast.
- `M-fn-matches-negated`: the closure's `matches` returns the opposite of what the closure says. Refused by the refinement checker.

Each patch was made by changing one line and running `diff -u`; its header says what it breaks.
