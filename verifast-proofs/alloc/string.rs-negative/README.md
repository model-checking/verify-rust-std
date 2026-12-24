# Challenge 10: negative tests

Each file in `mutants/` is a patch to `../string.rs/verified/` that breaks the proof or the code. `verify.sh` checks that every one of them is
refused:

- First, the proof without mutants has to pass, with the same VeriFast, sysroot and options. Otherwise a mutant could fail for a reason of its own.
- Each mutant has to be refused by VeriFast **while it verifies the function named in its header** (`Function:`). A parse or type error, or an
  error in another function, counts as a failure of the test.

The options are those of `../string.rs/verify.sh`, with debug assertions on. Like that script, this needs the VeriFast that
`../string.rs/build-verifast.sh` builds, so it is run by `.github/workflows/verifast-challenge-10.yml`. `JOBS` mutants are checked at a time.

## The mutants (69)
**`P-*` (16): a false postcondition.** The first `ens` of the contract also says `1 == 2`. One for each of the 14 functions of the challenge,
and for the `drop` of `Drain` and of `retain`'s guard. A proof that still passed would prove nothing.

**`M-*` (53): a planted bug, in the code or in the proof.** Each header says what it breaks. By function:
- `insert`, `insert_str`: no char-boundary check; too little reserved; a write or copy one byte too far; the length set one byte too long.
- `split_off`: no char-boundary check; split at another index than the checked one.
- `pop`: one byte of the removed char kept; the char taken as one byte long; the length of the first char used.
- `remove`: the length one byte too long; one byte too many moved; the char taken as one byte long; the tail moved one byte too far.
- `drain` and `Drain::drop`: either boundary check missing; the iterator one byte past the range; another range removed.
- `replace_range`: one end checked twice; one byte more replaced.
- `into_boxed_str`: a byte that is not valid UTF-8 (`0xFF`, a lone lead byte) appended.
- `retain` and its guard: no permit; the false SAFETY claim `del_bytes >= len_utf8` used; an invariant that says the stale bytes are valid; a
  write one byte too far; the length set to `idx`; the guard forgotten; one byte at a time.
- `from_utf16le`, `from_utf16be` and the `_lossy` pair (and `String + &str`): a missing share, ownership or lending step of the proof; the bytes read as
  `u16` not given back; a wrong offset for the aligned middle; the empty-slice case at an odd address skipped; a claim that no error is
  returned, or a false postcondition.

## How the patches were made
The `P-*` patches insert `1 == 2 &*& ` after the first `ens` of the function's contract. The `M-*` patches change one piece of the function. All were
made from `../string.rs/verified/` as it is in this commit, so a change to the proof may need them to be made again.
