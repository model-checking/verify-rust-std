# Pattern safety-contract chronology for Challenge 22

The original challenge permits assuming `pattern.rs` safety and functional correctness. Rust PR [#165681](https://github.com/rust-lang/rust/pull/165681) merged on 10 November 2026. The pinned Verify Rust Std target `f94155ef2983580c9c012740b75793df2922d2e5` is later and **already contains** `unsafe trait Pattern` and the exact `into_searcher` same-haystack guarantee in `library/core/src/str/pattern.rs:113,120–125`.

Rust issues [#164904](https://github.com/rust-lang/rust/issues/164904) and [#158265](https://github.com/rust-lang/rust/issues/158265), plus Verify Rust Std [#753](https://github.com/model-checking/verify-rust-std/issues/753), explain why the contract matters. Their history is context, not a source change after the pinned revision or a certificate for this proof. In particular, issue status must not be conflated with a discharged verification obligation.

The pinned direct-step docs and current docs agree on `DoubleEndedSearcher` non-crossing for `next()`/`next_back()`. They do not explicitly name optimized `next_match()`/`next_match_back()` mixed histories. The proof imports that stronger L7 interpretation and keeps it visible in the ledger.
