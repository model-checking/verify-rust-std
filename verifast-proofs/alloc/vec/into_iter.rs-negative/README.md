# Negative tests of the proof of `vec::IntoIter`

Each patch in `mutants/` changes `../into_iter.rs/verified` so that it must be refused. Its header names the mutant, what it
breaks, the function, and the tool that has to refuse it. `verify.sh` first checks that the proof without mutants passes, then
that each mutant is refused while VeriFast verifies the function it names (not, say, by a parse error).

For each function: `P-` mutants break a contract (a false postcondition, or a precondition that does not give what the code
needs) and `C-` mutants plant a bug in the code.

| Mutant | Function | What it breaks |
|---|---|---|
| `P-next-post` | `next` | The postcondition also says the result is `None` |
| `C-next-skip-two` | `next` | `ptr` moves on by two elements (`T` not zero-sized) |
| `C-next-zst-no-step` | `next` | For a zero-sized `T`, `end` is not moved back: the element returned is still counted |
| `P-next_back-post` | `next_back` | The postcondition also says the result is `None` |
| `C-next_back-skip-two` | `next_back` | `end` moves back by two elements (`T` not zero-sized) |
| `C-next_back-zst-no-step` | `next_back` | For a zero-sized `T`, `end` is not moved back |
| `P-size_hint-post` | `size_hint` | The count is said to be one more than the number of elements |
| `C-size_hint-offset-swapped` | `size_hint` | `offset_from_unsigned` with its pointers swapped (UB) |
| `C-size_hint-zst-count` | `size_hint` | For a zero-sized `T`, one element fewer is counted |
| `P-get_unchecked-post` | `__iterator_get_unchecked` | The postcondition also says `i == 0` |
| `P-get_unchecked-pre-other-element` | `__iterator_get_unchecked` | The precondition gives element `i + 1`, not `i` |
| `P-get_unchecked-pre-overflow` | `__iterator_get_unchecked` | The precondition drops the bound on the byte offset |
| `C-get_unchecked-wrong-element` | `__iterator_get_unchecked` | Element 0 is read instead of element `i` |
| `P-share-empty` | `IntoIter_share_full` | The share claims that no element remains |

All are refused by VeriFast.
