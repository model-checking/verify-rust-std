# Challenge 26: five unsafe functions of `alloc::rc`, with VeriFast

This is a partial solution of [Challenge 26](../../../doc/src/challenges/0026-rc.md). It covers five of the twelve unsafe
functions that the challenge requires, and none of its safe functions yet.

| Function | What its contract says |
|---|---|
| `Rc::from_raw`, `Rc::from_raw_in` | If stepping back from `ptr` by the offset of the field `value` stays in the address space and does not reach address 0 (`can_step_back`), the result holds the pointer to the `RcInner` whose `value` is at `ptr` (`inner_of_value`), and `from_raw_in` keeps `alloc`. |
| `Weak::from_raw`, `Weak::from_raw_in` | The same, but for the dangling value `usize::MAX`, which is kept as it is, without stepping back. |
| `Rc::get_mut_unchecked` | The caller gives the memory of the field `value` of the block, so the block is not dangling; the result is the address of that field, and the caller gets the memory back there. |

The private functions that these call have contracts and are verified too: `from_inner_in`, `from_ptr_in`, `is_dangling`,
`data_offset` and `data_offset_alignment`. The lemma `inner_of_value_is_inverse` shows that `inner_of_value` is right for a
sized `T`: stepping back from the address of `value` gives the block again.

Every contract also says that the function does not panic, and the paths after a panic are checked (VeriFast runs without
`-ignore_unwind_paths`). The proof holds with debug assertions on and off.

## What the contracts do not say

- **Nothing about ownership or the counts.** The contracts are about addresses: they show that the pointer arithmetic in the
  bodies is allowed and gives the right block. They do not say that the caller gives up a strong or weak reference.
  `get_mut_unchecked` asks for the memory of the value at the time of the call, which rules out a dangling block. It does
  not say what its safety section asks for the life of the result: the memory is given back at once and is not tied to
  the `&mut T`, so two such references, or a write through a raw pointer while one lives, are not refused. Nor does it say
  that the inner type is exactly the same. Saying those needs an interpretation of `Rc` and `Weak` (what owning and sharing
  one means), which this proof does not have yet. VeriFast's default for a struct without public fields, such as `Rc`, is
  an ownership that never holds, so a contract that asks for `<Rc<T, A>>.own` without defining it could never be met. So
  the other seven unsafe functions are not done: the two `assume_init` call the safe `into_inner_with_allocator`, whose
  contract would have to ask for that ownership, the four strong-count functions call `clone` or `drop` of `Rc`, and
  `downcast_unchecked` is about `dyn Any`, which this VeriFast does not support.
- **`get_mut_unchecked` is shown for a `T` whose last field has a fixed offset** (a sized `T`, or a slice). VeriFast takes the
  offset of a last field of type `T: ?Sized` to be one number for each type; for a trait object it depends on the value. The
  challenge allows proofs for generic `T` to be limited to primitive types. The four `from_raw` functions do not use that
  offset: they compute it from the value's alignment. But they are not shown for trait objects either: `data_offset` calls
  `Alignment::of_val_raw`, whose contract in VeriFast's library asks for nothing about the vtable, which the code needs to be
  valid. So all five are shown for sized `T` and slices.

## The code

`original/rc.rs` is `library/alloc/src/rcs/rc.rs`, byte for byte. `verified/rc.rs` is that file with contracts and ghost code,
and six lines changed because the toolchain of the pinned VeriFast (nightly-2026-09-25) is older than the library's
(`verified-differences.txt` lists every difference of code):

- `#[rustc_assert_variance(covariant)]`, on `RcInner` and `Rc`, is not known to that toolchain: it is put in a comment.
- `#[rustc_diagnostic_item = "Rc"]` and `= "RcWeak"` would be defined twice (by `alloc` and by this crate): each is made a
  `#[doc]` attribute.
- `intrinsics::abort_immediate()`, in `inc_strong` and `inc_weak`, is not in that toolchain: it is `intrinsics::abort()`.
  Neither function is verified here.

`verified/lib.rs` is the crate root, which compiles `rc.rs` as a module of its own crate.

## Checks

`verify.sh` runs `../../check-proof.sh` (the checks that the VeriFast proofs share): the original is the library's file, the
code of `verified/` differs from it only as `verified-differences.txt` says, nothing is assumed (the only lines with the
word `assume` are three comments of the library), no trusted item in the proof's own files, the one lemma is `lemmas.txt`'s, and every other input is
pinned by its SHA-256 in `inputs.txt`. Then it runs VeriFast with debug assertions on and off, and asks for 0 errors, 175
statements, and each of the eleven functions and lemmas above among those verified.

`../rc.rs-negative/verify.sh` runs 26 mutants (`mutants.txt`): a false postcondition, a weakened precondition or a planted
bug in the code, at least two for each function. Each has to be refused while VeriFast verifies the function it changes.

## VeriFast

The proof needs commit 31931626959f93feae338af86328f237fe2b2555 of https://github.com/tonygair/verifast (branch
`ch16-adapters-2026-12-23`), VeriFast 26.10 with changes that are not yet in a release. `build-verifast.sh DIRECTORY` builds it
from source, checking the commit and its Git tree. The proof relies on contracts in that VeriFast's library that are trusted,
not proved, and that are not in the 26.10 release: those of `ptr::byte_sub`, `Alignment::of_val_raw`, `Layout::new`, `size` and
`padding_needed_for`, the rule `close_Alignment_own`, and the layout rule for `repr(C)` structs (`c_struct_layout`); the lemma
`align_up_unique` is from there too. Then:

    export PATH=DIRECTORY/bin:$HOME/.rustup/toolchains/nightly-2026-09-25-<host>/bin:$PATH
    bash verify.sh
    bash ../rc.rs-negative/verify.sh
