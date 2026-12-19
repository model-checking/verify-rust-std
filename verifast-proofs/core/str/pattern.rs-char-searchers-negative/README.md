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

The options are those of `../pattern.rs-char-searchers/verify-panics.sh`: paths after a panic included for every declaration,
overflow checks on.
Like that script, this needs the changed VeriFast that `../pattern.rs-char-searchers/README.md` names, so it is run by
`.github/workflows/verifast-challenge-20.yml` and is not called from `check-verifast-proofs-negative.sh`. With release 26.10,
every mutant would fail, but for the wrong reason.

## The mutants

**`P-*` (22): a false postcondition.** The postcondition of the declaration also says `1 == 2`. A proof that still passed would
prove nothing. One for each declaration of the char searchers with a contract and a body in `verified/`: the default methods of
`Searcher` and `ReverseSearcher`, `CharSearcher` (`utf8_size`, `next`, `next_match`, `next_back`, `next_match_back`),
`into_searcher` of `char` and of `MultiCharEqPattern`, `MultiCharEq::matches` of a closure, `MultiCharEqSearcher` (`next`,
`next_back`) and the six methods of `searcher_methods!`; and `MultiCharEq::matches` of `[char; N]`, of `&[char; N]` and of
`&[char]`, whose proofs are in `verified-unwind/` (`P-arr-matches`, `P-arrref-matches`, `P-slice-matches`).

**`U-*` (17): a false postcondition after a panic.** The same, in `on_unwind_ens`, for each declaration that may panic: in
`verified/` (the four default methods, the closure's `matches`, `next` and `next_back` of `MultiCharEqSearcher`, and `next` and
`next_back` of `searcher_methods!`), and in `verified-unwind/` for the six declarations that are checked there too and may panic,
and for `matches` of `[char; N]` and of `&[char]`. A proof that still passed would not reach the paths after a panic. Declarations
that say `on_unwind_ens false` have no such mutant.

**`L-*` (3): a false lemma about UTF-8.** The lemmas that replace what the specs of `encode_utf8` and `next_back` used to assume:
- `L-char-utf8-facts-lead`: the lead byte of an encoding gives one byte more than its length. Refused by VeriFast.
- `L-utf8-four-bytes-bound`: the lead digit of a four-byte code is at most 3 (it can be 4). Refused by VeriFast.
- `L-char-back-valid-lead`: where `next_back` cuts, the lead byte gives one byte more than the char's length. Refused by VeriFast.

**`M-*` (22): a mutated body or contract.**
- `M-char-next-back-no-lemma`: CharSearcher::next_back without the lemma that its new back finger is a char boundary (the spec of `Chars::next_back` no longer says so). Refused by VeriFast.
- `M-multi-next-no-unwind-close`, `M-multi-next-back-no-unwind-close`: `next`, `next_back` of `MultiCharEqSearcher` without the ghost step that shows `C` again where `matches` panics. Refused by VeriFast.
- `M-wrapper-next-no-unwind-close`: `next` of `searcher_methods!` without the ghost step that shows `C` again where the inner `next` panics. Refused by VeriFast.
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
- `M-arr-matches-cannot-panic`: the `matches` of `[char; N]` says that it never panics (`on_unwind_ens false`), but `contains` may (it calls `T::eq`). Refused by VeriFast, on the path after `contains` panics.
- `M-arr-matches-no-slice-share`: the `matches` of `[char; N]` calls `contains` without the ghost step that makes the share of the slice from that of the array. Refused by VeriFast.
- `M-arr-matches-negated`: the `matches` of `[char; N]` returns the opposite of `contains` (in `verified/`; the proved copy in `verified-unwind/` has the same code, which `verify.sh` checks as text). Refused by the refinement checker.
- `M-arrref-matches-cannot-panic`: the `matches` of `&[char; N]` says that it never panics (`on_unwind_ens false`), but `contains` may. Refused by VeriFast, on the path after `contains` panics.
- `M-arrref-matches-no-share-mono`: the `matches` of `&[char; N]` makes the share of the slice without the ghost step that moves the array's share to the shorter lifetime at which `c` is shared; there is then no share of the array at that lifetime. Refused by VeriFast.
- `M-arrref-matches-negated`: the `matches` of `&[char; N]` returns the opposite of `contains` (in `verified/`, as for `[char; N]`). Refused by the refinement checker.
- `M-slice-matches-cannot-panic`: the `matches` of `&[char]` says that it never panics (`on_unwind_ens false`), but `contains` may. Refused by VeriFast, on the path after `contains` panics.
- `M-slice-matches-no-share-mono`: the `matches` of `&[char]` calls `contains` without the ghost step that moves the slice's share to the shorter lifetime at which `c` is shared; `contains` then takes the slice at the reference's own lifetime, where `c` has no share. Refused by VeriFast.
- `M-slice-matches-negated`: the `matches` of `&[char]` returns the opposite of `contains` (in `verified/`, as for `[char; N]`). Refused by the refinement checker.

Each patch was made by changing one line and running `diff -u`; its header says what it breaks. It must apply exactly where its
hunk says: `verify.sh` refuses a patch that applies only with an offset, because where several methods have the same lines around
them (the bodies of a macro), an offset could put the change in another method than the one VeriFast checks.
