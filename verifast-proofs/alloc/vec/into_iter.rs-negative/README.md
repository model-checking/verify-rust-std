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
| `P-size_hint-post` | `size_hint` (refused in `as_slice`) | The count is said to be one more than the number of elements. VeriFast verifies `as_slice` first, which calls `len` and so `size_hint`, and makes a slice of that count: that is refused |
| `C-size_hint-offset-swapped` | `size_hint` | `offset_from_unsigned` with its pointers swapped (UB) |
| `C-size_hint-zst-count` | `size_hint` | For a zero-sized `T`, one element fewer is counted |
| `P-get_unchecked-post` | `__iterator_get_unchecked` | The postcondition also says `i == 0` |
| `P-get_unchecked-pre-other-element` | `__iterator_get_unchecked` | The precondition gives element `i + 1`, not `i` |
| `P-get_unchecked-pre-overflow` | `__iterator_get_unchecked` | The precondition drops the bound on the byte offset |
| `C-get_unchecked-wrong-element` | `__iterator_get_unchecked` | Element 0 is read instead of element `i` |
| `P-advance_by-post` | `advance_by` | The postcondition says the result is always `Ok`, which is false if fewer than `n` elements remain |
| `C-advance_by-drop-n` | `advance_by` | `n` elements are dropped instead of `min(len, n)`: past the end if `n > len` |
| `C-advance_back_by-drop-front` | `advance_back_by` | The first elements are dropped instead of the last ones (a double drop later) |
| `P-as_slice-post` | `as_slice` | The postcondition says the slice is empty |
| `P-as_raw_mut_slice-post` | `as_raw_mut_slice` | The postcondition says the slice is empty |
| `C-as_mut_slice-from-end` | `as_mut_slice` | The `&mut [T]` is made of one element at `end`, past the last element: a dangling mutable reference. VeriFast refuses the `&mut *` itself, as there is no element there |
| `P-next_chunk-post` | `next_chunk` | The postcondition says the result is always `Ok`, which is false if fewer than `N` elements remain |
| `C-next_chunk-range-plus-one` | `next_chunk` | `array::IntoIter` is given the range `0..len + 1`: element `len` is not initialized |
| `C-next_chunk-no-forget` | `next_chunk` | The elements moved out are not forgotten (`T` not zero-sized, fewer than `N` remain): they would be dropped twice |
| `C-next_chunk-no-advance` | `next_chunk` | `ptr` is not moved on after `N` elements are moved out: they would be yielded and dropped twice |
| `P-share-empty` | `IntoIter_share_full` | The share claims that no element remains |

All are refused by VeriFast.
