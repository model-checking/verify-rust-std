# Challenge 21: negative tests

Each file in `mutants/` is a patch to `../pattern.rs-str-searcher/verified/` that breaks the proof or the code. `verify.sh` checks that
every one of them is refused, with debug assertions on and with them off:

- First, the proof without mutants has to pass, with the same VeriFast, the same refinement checker and the same options: the
  refinement check, and every declaration that a mutant changes. Otherwise a mutant could fail for a reason of its own.
- A mutant marked `Refused-by: verifast` has to be refused by VeriFast, with the message that starts as its `Expect` field says.
  VeriFast checks only the declaration that the mutant changes (`-focus` on its `Focus` line), so the error is an error in that
  declaration. Every mutation replaces one line by one line, so that line is the same with and without the mutant.
- A mutant marked `Refused-by: refinement-checker` has to be refused by the refinement checker. These change what the code computes
  but keep it safe. Only the comparison with `original/` catches them.

The options are those of `../pattern.rs-str-searcher/verify.sh`: paths after a panic included. Like that script, this needs the
changed VeriFast that `../pattern.rs-str-searcher/README.md` names, so it is run by `.github/workflows/verifast-challenge-21.yml` and is
not called from `check-verifast-proofs-negative.sh`. With release 26.10, every mutant would fail, but for the wrong reason.

## The mutants

**`P-*` (22): a false postcondition.** The postcondition of the declaration also says `1 == 2`. A proof that still passed would
prove nothing. One for each declaration with a contract and a verified body: the default methods of `Searcher` and
`ReverseSearcher`, `into_searcher` of `&str`, `StrSearcher` (`new`, `next`, `next_match`, `next_back`, `next_match_back`),
`TwoWaySearcher` (`new`, `byteset_contains`, `next`, `next_back`, `maximal_suffix`, `reverse_maximal_suffix`) and the three methods
of `MatchOnly` and of `RejectAndMatch`. Not `byteset_create`: its body is assumed (`assume_correct`, README.md T1), so VeriFast takes
any postcondition of it; that is what "assumed" means, and it is listed as such.

**`U-*` (7): a false postcondition after a panic.** The same, in `on_unwind_ens`, for each of those declarations that may panic
(the four default methods, `into_searcher`, `StrSearcher::new` and `reverse_maximal_suffix`). A proof that still passed would not
reach the paths after a panic. `reverse_maximal_suffix` can panic only in its `debug_assert!`, so with debug assertions off it has
no path after a panic; its mutant runs with debug assertions on only (`Debug: on`). Declarations that say `on_unwind_ens false`
have no such mutant.

**`M-*` (7): a mutated body.**
- `M-twoway-next-past-end`: TwoWaySearcher::next reads the haystack one byte further than it checked (right part). Refused by VeriFast.
- `M-twoway-next-left-past-end`: TwoWaySearcher::next reads the haystack one byte further than it checked (left part). Refused by VeriFast.
- `M-twoway-next-back-past-end`: TwoWaySearcher::next_back reads the haystack one byte further than it checked (left part). Refused by VeriFast.
- `M-twoway-next-back-right-past-end`: TwoWaySearcher::next_back reads the haystack one byte further than it checked (right part). Refused by VeriFast.
- `M-strsearcher-next-empty-byte`: StrSearcher::next with an empty needle steps one byte instead of one char: off a char boundary. Refused by VeriFast.
- `M-twoway-next-shift-too-far`: TwoWaySearcher::next shifts one byte more than the period: it can miss a match. Refused by the refinement checker.
- `M-twoway-byteset-half`: TwoWaySearcher::byteset_create builds another byte set: early rejects go wrong. Refused by the refinement checker.

Each patch was made by changing one line and running `diff -u`; its header says what it breaks. The whole run takes about three
minutes.
