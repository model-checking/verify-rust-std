# Supplementary strict profile — local proof evidence

This is distinct from the stock profile run by CI. It uses a modified VeriFast based on 26.10, modified bundled specs, and a source view derived from #599. The 22 focused checks used `-Cpanic=unwind`, without `-ignore_unwind_paths` or `-allow_assume` on those runs.

| Selected body not checked in stock CI | Strict local result | Proof obligation |
| --- | --- | --- |
| `Iterator::next_chunk` | 165 statements | Generic `T` and symbolic const `N`; transfer of initialized ownership to either the full array or the live interval of the partial result, including zero-sized values. |
| `Iterator::try_fold` | 147 statements | Remaining-iterator ownership after short-circuiting or a modeled callback unwind. |
| `IntoIter::drop` | 32 statements (plus 19 for the separately checked guard destructor) | Payload and backing-allocation cleanup on the checked paths. |

The focused target count is **22/22**. Separate supporting receipts cover 78 supporting bodies, six dependency spot checks, 16 historical caller bodies in their own adapted source view, and 122 expected control outcomes. These counts do not increase the number of targets. The final append helper checks an existing backing-allocation permission being lent and restored across the call to `as_slice`; the two ghost annotations did not change the pinned compiler MIR for that helper.

## Identity and reproduction boundary

- Pinned modified verifier SHA-256: `6234ea7f7329a49937b0414e1385d4109f372c4b8bbf2d417f08a309afc0b3a4`.
- Recorded primary verified Rust tree identity: `e01e85ef2a0bac3c6f68eb94c7e5a6b6c8066bb7668fd10820188a4e76a7e8d9`.
- [`strict-verified.patch`](strict-verified.patch) applies to a **scratch copy of the materialized stock stage**, at its root. It reconstructs the strict **verified source and proof-local spec** (check [`STRICT_VERIFIED.sha256`](STRICT_VERIFIED.sha256)). It does not reconstruct the strict original/refinement stages or the modified checker and its bundled specs. This overlay is source for review, not a stock CI option.

The strict whole-crate run stops at the inherited `subtype_layout` assumption; allowing assumptions gives the recorded 5,926-statement aggregate. The strict annotation-to-proof source comparison stops at `as_raw_mut_slice`. The patched allocator specs exclude some unwind outcomes, so the exceptional-path claims are relative to the imported contracts. None of these scoped results establishes complete production-source correspondence.
