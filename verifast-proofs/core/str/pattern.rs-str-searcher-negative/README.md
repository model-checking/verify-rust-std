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

Since `byteset_create` is proved (it was assumed before, as T1), the mutants carry its new line numbers, and seven were
added for it: `P-twoway-byteset-create`, `U-twoway-byteset-create` and five `M-twoway-byteset-*` (below).

Ten more (`P-lib-*` and `M-lib-*`, below) are for the library functions proved in `../pattern.rs-str-searcher/client/library_bodies.rs`
from core's code. Their patches change that file, and their `Focus` is `library_bodies.rs:LINE`: `verify.sh` then adds the
client to the copy of `verified/` the same way `../pattern.rs-str-searcher/verify.sh` does.

**`P-*` (28): a false postcondition.** The postcondition of the declaration also says `1 == 2`. A proof that still passed would
prove nothing. One for each declaration with a contract and a verified body: the default methods of `Searcher` and
`ReverseSearcher`, `into_searcher` of `&str`, `StrSearcher` (`new`, `next`, `next_match`, `next_back`, `next_match_back`),
`TwoWaySearcher` (`new`, `byteset_create`, `byteset_contains`, `next`, `next_back`, `maximal_suffix`, `reverse_maximal_suffix`),
the three methods of `MatchOnly` and of `RejectAndMatch`, and in `library_bodies.rs` `str::floor_char_boundary`,
`str::ceil_char_boundary`, `char::len_utf8`, the private `len_utf8(code)` and `u8::is_utf8_char_boundary`.

**`U-*` (8): a false postcondition after a panic.** The same, in `on_unwind_ens`, for each of those declarations that may panic
(the four default methods, `into_searcher`, `StrSearcher::new`, `byteset_create` and `reverse_maximal_suffix`). A proof that still passed would not
reach the paths after a panic. `reverse_maximal_suffix` can panic only in its `debug_assert!`, so with debug assertions off it has
no path after a panic; its mutant runs with debug assertions on only (`Debug: on`). Declarations that say `on_unwind_ens false`
have no such mutant.

**`M-*` (17): a mutated body.**
- `M-twoway-next-past-end`: TwoWaySearcher::next reads the haystack one byte further than it checked (right part). Refused by VeriFast.
- `M-twoway-next-left-past-end`: TwoWaySearcher::next reads the haystack one byte further than it checked (left part). Refused by VeriFast.
- `M-twoway-next-back-past-end`: TwoWaySearcher::next_back reads the haystack one byte further than it checked (left part). Refused by VeriFast.
- `M-twoway-next-back-right-past-end`: TwoWaySearcher::next_back reads the haystack one byte further than it checked (right part). Refused by VeriFast.
- `M-strsearcher-next-empty-byte`: StrSearcher::next with an empty needle steps one byte instead of one char: off a char boundary. Refused by VeriFast.
- `M-twoway-next-shift-too-far`: TwoWaySearcher::next shifts one byte more than the period: it can miss a match. Refused by the refinement checker.
- `M-twoway-byteset-half`: TwoWaySearcher::byteset_create builds another byte set: early rejects go wrong. Refused by the refinement checker.
- `M-twoway-byteset-wrong-mask`: byteset_create masks with 0x7f: a shift by 64 or more. Refused by VeriFast (focus on the closure's line).
- `M-twoway-byteset-unmasked-shift`: byteset_create shifts by the byte unmasked. Refused by VeriFast (focus on the closure's line).
- `M-twoway-byteset-wrong-result`: byteset_create combines with `&`: another byte set. Refused by the refinement checker.
- `M-twoway-byteset-no-giveback-unwind`: byteset_create's `on_unwind` does not take the lent bytes back. Refused by VeriFast.
- `M-twoway-byteset-no-end-lifetime`: after `fold`, byteset_create does not end the lifetime the bytes were lent to. Refused by VeriFast.
- `M-lib-floor-char-boundary`: str::floor_char_boundary returns index - 4 where core returns index - 3. Refused by VeriFast (underflow).
- `M-lib-ceil-char-boundary`: str::ceil_char_boundary steps two bytes at a time. Refused by VeriFast.
- `M-lib-char-len-utf8`: char::len_utf8 measures half the code point. Refused by VeriFast.
- `M-lib-len-utf8-code`: the private len_utf8(code) says 2 bytes for an ASCII code. Refused by VeriFast.
- `M-lib-u8-is-utf8-char-boundary`: u8::is_utf8_char_boundary compares with `>` instead of `>=`. Refused by VeriFast.

Each patch was made by changing one line and running `diff -u`; its header says what it breaks. The whole run takes about three
minutes.
