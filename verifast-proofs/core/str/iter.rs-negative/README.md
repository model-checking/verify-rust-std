# Challenge 22: negative tests

Each file in `mutants/` is a patch to `../iter.rs/verified/` that breaks the proof or the code. `verify.sh` checks that every one
of them is refused:

- First, the proof without mutants has to pass, with the same VeriFast, the same refinement checker and the same options. Otherwise a
  mutant could fail for a reason of its own.
- A mutant marked `Refused-by: verifast` has to be refused by VeriFast **while it verifies the function named in its header**. A parse
  or type error, or an error in another function, counts as a failure of the test.
- A mutant marked `Refused-by: refinement-checker` has to be refused by the refinement checker. These change what the code computes but
  keep it safe, so VeriFast accepts them. Only the comparison with `original/` catches them (see "What is not proved" in
  `../iter.rs/README.md`).

The options are those of run 1 of `../iter.rs/verify.sh`: all functions, with the paths after a panic, debug assertions on.
Like that script, this needs the changed VeriFast that `../iter.rs/README.md` names, so it is run by
`.github/workflows/verifast-challenge-22.yml` and is not yet called from `check-verifast-proofs-negative.sh`. With release 26.10, every
mutant would fail, but for the wrong reason.

## The mutants

**`P-*` (22): a false postcondition.** The postcondition of the function also says `1 == 2`. A proof that still passed would prove
nothing. One for each of the 16 functions of the challenge, and for the six helpers that are verified with them
(`start_bytes__VeriFast_wrapper`, the two named closures, and three functions of `lib.rs`).

**`U-*` (13): a false postcondition after a panic.** The same, in `on_unwind_ens`, for each of those functions that may panic. A proof
that still passed would not reach the paths after a panic. (Functions whose contract says that they never panic, `on_unwind_ens false`,
have no such mutant: `1 == 2 &*& false` holds wherever `false` does. That claim is tested by the control in `../iter.rs/verify.sh`.)

**`M-*` (24): a mutated body.**
- `M-adv-closure-write`: The closure in advance_by writes through a pointer it does not own. Refused by VeriFast.
- `M-adv-cont`: advance_by skips two bytes per continuation byte, which may be past the end. Refused by VeriFast.
- `M-adv-count-chunk`: advance_by counts each character in a chunk twice: a wrong count. Refused by the refinement checker.
- `M-adv-count-tail`: advance_by does not count the characters after the chunks: a wrong count. Refused by the refinement checker.
- `M-adv-no-cont-check`: advance_by skips every byte after the chunks, not just continuation bytes: the count of characters is wrong. Refused by the refinement checker.
- `M-adv-read`: advance_by reads the byte after each byte of a chunk, one past the chunk at the end. Refused by VeriFast.
- `M-adv-skip`: advance_by skips one byte past the chunks, which may be past the end (unwrap_unchecked of an Err). Refused by VeriFast.
- `M-adv-skipped`: advance_by counts one byte more per chunk than the chunk has. Refused by VeriFast.
- `M-adv-slurp`: advance_by skips one byte more than the character has. Refused by VeriFast.
- `M-bytes-get_unchecked-index`: Bytes' __iterator_get_unchecked reads one byte further than it may. Refused by VeriFast.
- `M-chars-next-char`: Chars' next makes a char of a value that may not be a char (a surrogate or past 0x10FFFF). Refused by VeriFast.
- `M-chars-next_back-char`: Chars' next_back makes a char of a value that may not be a char. Refused by VeriFast.
- `M-copied-get_unchecked-index`: Copied's __iterator_get_unchecked reads index 0, which the iterator may no longer own. Refused by VeriFast.
- `M-matches-next_back-range`: Matches' next_back returns a match one byte too long (may read out of bounds). Refused by VeriFast.
- `M-matchind-next-range`: MatchIndices' next returns a match that may start inside a character. Refused by VeriFast.
- `M-split-get_end-range`: get_end returns one byte past the end of the string (reads out of bounds). Refused by VeriFast.
- `M-split-next-range`: next swaps the ends of the piece it returns. Refused by VeriFast.
- `M-split-next-start`: next resumes one byte after the match, which may be inside a character. Refused by VeriFast.
- `M-split-next_back-end`: next_back moves the end to one byte after the match's start, which may be inside a character. Refused by VeriFast.
- `M-split-next_back_inclusive-range`: next_back_inclusive returns a piece that may start inside a character. Refused by VeriFast.
- `M-split-next_inclusive-start`: next_inclusive resumes one byte after the match, which may be inside a character. Refused by VeriFast.
- `M-split-remainder-range`: remainder returns a piece that may start inside a character, or past its end. Refused by VeriFast.
- `M-zip-spec-index`: slice::Iter's try_get_unchecked reads index 0 instead of index. Refused by VeriFast.
- `M-zip-try_get_unchecked-index`: try_get_unchecked reads index 0 instead of idx. Refused by VeriFast.

## How the patches were made

The `P-*` and `U-*` patches insert `1 == 2 &*&` after the first `ens` or `on_unwind_ens` of the function's contract. The `M-*` patches
change the first occurrence of a piece of code in the function. All were made from `../iter.rs/verified/` as it is in this commit, so
a change to the proof may need them to be made again.
