# Pattern contract mapping — pinned target and current docs

The proof targets commit `f94155ef2983580c9c012740b75793df2922d2e5` and changes no `library/` source. Its pinned `pattern.rs` **already** declares `unsafe trait Pattern` (line 113) and requires `into_searcher` to preserve the supplied haystack (lines 120–125). Current Rust documentation corroborates those requirements; it does not add them after this proof target.

| Evidence | What it supports | Limit |
|---|---|---|
| Pinned `Pattern::into_searcher` and `Searcher::haystack`; current docs U1/U2 | Same-haystack construction and stable getter | The VeriFast ownership/share rules are not derived from prose. |
| Pinned `Searcher`/`ReverseSearcher`; current docs U2/U3 | Individual UTF-8-boundary range and directional-order guarantees | The full mixed-direction joint front/back contract still needs interpretation. |
| Pinned `DoubleEndedSearcher`; current docs U4 | Direct `next()`/`next_back()` reverse-order and non-crossing conditions | Optimized `next_match()`/`next_match_back()` are not named verbatim. L7 remains imported. |
| Challenge 22 (C22) | Allows assuming `pattern.rs` function safety and correctness | It does not itself body-prove the six lifecycle/resource laws. |

Six original lifecycle laws (L1–L6) and exclusive-reference operations remain proof-model assumptions; full L6 is still used at one ghost initializer. At the nonghost shared-`remainder` path, native `init_ref_share_m` proves physical sharing and initialized borrowing, while a separately imported observation-rebind law transports only the same-haystack observation. L7 remains a semantic bridge for optimized mixed-direction calls. These are eight named imported core laws (six original, L7, rebind); current Rust documentation does not body-prove the resource mechanics or the optimized joint-window law. The main 16-target verifier result is conditional on this exact interface, not a universal proof of every external `Pattern` implementation.

See `UPSTREAM_PATTERN_CONTRACT_2026_12_12.json` for the item-by-item map and `UPSTREAM_PATTERN_SAFETY_HISTORY.md` for the chronology.

Sources: [pinned pattern.rs](https://github.com/model-checking/verify-rust-std/blob/f94155ef2983580c9c012740b75793df2922d2e5/library/core/src/str/pattern.rs), [current Pattern docs](https://doc.rust-lang.org/nightly/std/str/pattern/trait.Pattern.html), [current Searcher docs](https://doc.rust-lang.org/nightly/core/str/pattern/trait.Searcher.html), [current DoubleEndedSearcher docs](https://doc.rust-lang.org/nightly/core/str/pattern/trait.DoubleEndedSearcher.html), [Challenge 22](https://model-checking.github.io/verify-rust-std/challenges/0022-str-iter.html).
