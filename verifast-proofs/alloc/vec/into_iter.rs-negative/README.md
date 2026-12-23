# Negative tests of the proof of `vec::IntoIter`

Each patch in `mutants/` changes `../into_iter.rs/verified` so that it must be refused. Its header names the mutant, what it
breaks, the function, and the tool that has to refuse it. `verify.sh` first checks that the proof without mutants passes, then
that each mutant is refused while VeriFast verifies the function it names (not, say, by a parse error).

For each function: `P-` mutants break a contract (a false postcondition, or a precondition wider than the library's safety
condition) and `C-` mutants plant a bug in the code.

| Mutant | Function | Refused by |
|---|---|---|
| `P-size_hint-post` | `size_hint` | VeriFast |
| `C-size_hint-offset-swapped` | `size_hint` | VeriFast |
| `C-size_hint-zst-count` | `size_hint` | refinement checker (the count is safe but wrong) |
| `P-get_unchecked-post` | `__iterator_get_unchecked` | VeriFast |
| `P-get_unchecked-pre-wide` | `__iterator_get_unchecked` | VeriFast |
| `C-get_unchecked-off-by-one` | `__iterator_get_unchecked` | VeriFast |
| `P-share-empty` | `IntoIter_share_full` | VeriFast |
