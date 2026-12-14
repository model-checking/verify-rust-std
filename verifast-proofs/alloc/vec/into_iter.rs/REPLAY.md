# Strict replay scope

The published stage reconstructs the source used by the pinned modified verifier, including all 72 verified Rust files and the proof-local external spec. [PROFILE.json](PROFILE.json) identifies the checker, exporter, imported model, compiler selection, and source. [TARGETS.tsv](TARGETS.tsv) contains the fresh selected-body results and log identities; statements identify nonempty checked bodies, not proof scope on their own.

The focused Linux x86-64 checks use Redux, `-skip_specless_fns -allow_dead_code -extern_spec std=alloc-intrinsics.rsspec`, and Rust `-Cpanic=unwind`. They do not use `-allow_assume` or `-ignore_unwind_paths`. Previously recorded supporting evidence (78 bodies, six dependency spots, 16 historical caller bodies in a separate source view, and 122 expected control outcomes in a separate cohort) was not rerun or counted in the fresh 22-target replay.

The focused run is not an assumption-free aggregate proof. The previous whole-crate run first stopped at the inherited `subtype_layout` assumption in `raw_vec/mod.rs`; allowing assumptions gave the recorded 5,926-statement aggregate. Imported specifications and selected assumed wrappers remain trusted, including allocator contracts that exclude some unwind outcomes. The strict directive-to-proof source comparison stops at `as_raw_mut_slice`; these focused results do not establish end-to-end equivalence to the unchanged production sources.

The [Checker tooling](tooling/README.md) builds this patch and replays the same selected bodies in the dedicated experimental job. It records new build hashes and receipts separately from the local archival run above.
