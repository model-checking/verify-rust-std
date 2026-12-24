# Composed native iterator clients

This supplement keeps the complete 2,399-statement CH22 candidate unchanged and adds nine checked client functions. The extended run checks 2,506 statements. The count is a coverage checksum, not a measure of mathematical strength.

Six clients start with ordinary owned `P`, a live shared haystack, and a symbolic `usize` count. They call the source-aligned constructor for `Split`, `RSplit`, `Matches`, `RMatches`, `MatchIndices`, or `RMatchIndices`, execute the requested number of public iterator steps, then return the still-owned iterator and one further result. The two repeated-step helpers use loop invariants: the count is unbounded within the target's `usize`, with checked subtraction. A general owned iterator helper supplies the final step. Reverse iterator families exercise their native reversed `Iterator::next` implementation.

Every client is checked with unwind paths enabled. Normal return preserves ownership; if a call unwinds, the compiler's cleanup must safely dispose of the owned iterator. This is not a `catch_unwind` demonstration of resuming the same local iterator. The main candidate separately checks native mutable-reference restoration in its public safety proofs.

The clients call through the ordinary `Iterator` contract. The native implementations' corresponding safety/trait implications are checked in the same full run. There is no added Pattern law, runtime specification, assumed body, or executable target change. Discarded search results contain only integers and shared string references; their ghost ownership predicates are deliberately discarded, while iterator ownership remains in the loop invariant.

Three closing braces of forward-constructor clients carry local `allow_dead_code` directives for unreachable cleanup locations, matching the native constructor profile's existing treatment. The final run has no global dead-code permission and no focus flag. A separate rejection control inserts `assert false` after the final constructed-and-stepped result; it must fail at that assertion. This verifies that the composed normal path is reachable under the stated preconditions.

`SOURCE_BINDING.json` checks every baseline Rust input byte-for-byte, permitting only the exact additional module declaration in `str/mod.rs` and the new client source. The Pattern specification is identical to the frozen candidate. `EXPECTED_COVERAGE.json` requires all baseline bodies/prototypes and all nine additional client bodies and prototype checks.

`proof_controls/check.py` also checks the existing false-after-native-remainder and bare-marker-without-live-state rejections. Focus and global dead-code permission are used only for these rejection diagnostics, never the positive full proof.

The integrated repository runner stages immutable copies and performs both arithmetic configurations with the pinned repaired verifier. These clients retain the main candidate's explicit Pattern-module and toolchain trust boundaries. They do not prove generic sharing-model realization, callback purity, functional match completeness, or bounty acceptance.
