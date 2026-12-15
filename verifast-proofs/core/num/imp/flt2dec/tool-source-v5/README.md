# Source-pinned VeriFast build for CH28

The base is Anthony Gair's public VeriFast fork at `c4b40d56ae6268422b56c8c5ab66d0aded177dc0`, tree `0a762c5a1ca65dfcd316364892109b59fcaa6566`. VeriFast's original [MIT notice](VeriFast-LICENSE.md) is retained. Dependencies are acquired from pinned sources or releases under their own licenses; this checkout does not redistribute their binaries.

`patches/CH28_V3_17_OVERLAY_DELTA_FROM_C4B40.patch` is the authoritative exact-byte delta for the 17 overlays. `CH28_V3_17_OVERLAY_NORMALIZED_REVIEW.patch` is a review view; the exact file, not the normalized view, reconstructs the source. `UNWIND_CORRESPONDENCE_V2.patch` and `READONLY_GHOST_MUT_V1.patch` complete the selected comparator and exporter profile. `reconstruct_source.py` checks the pinned public commit/tree, base archive, and all 3,752 resulting source-file hashes. The workflow then builds the exporter, decoder, VeriFast and comparator from source before running the proof.

The source deltas and library model are separate trusted inputs. Successful rebuilding does not establish binary bit-identical reproduction across hosts, proof-tool soundness or committee approval.
