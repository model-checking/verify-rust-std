# Challenge 28 — source-built strict-bound proof candidate

This proposal covers the 12 flt2dec, Grisu, and Dragon targets in [Challenge 28](https://model-checking.github.io/verify-rust-std/challenges/0028-flt2dec.html), against the pinned Rust source revision. It leaves production `library/` unchanged. The selected Rust proof and model bytes match the locally verified strict-bound profile.

The selected local run checked **5,857 statements** in one combined unit, passed strict source comparison, and matched 13 source controls, 11 round-up controls, and two positive baselines. This is a safety proof under explicit library and tool models, not a proof of decimal correctness or of the verifier. See [the trust ledger](IMPORT_TRUST_LEDGER.md) and [reverse-scan certificates](certificates/README.md).

## Reviewer supplement

The [reviewer bundle](reviewer/README.md) adds an exact source map, a named verification census and scratch replays of the strengthened imports. These supplemental checks are distinct from the existing [hosted CH28 gate](https://github.com/model-checking/verify-rust-std/actions/runs/49069186573). The selected proof, model and workflow inputs are unchanged.

## Replay

The [CH28 workflow](../../../../../.github/workflows/verifast-ch28-strict-native.yml) acquires pinned public source, Rust components and tool dependencies. It then builds the exporter, verifier and comparator and runs the exact proof and controls in a network-isolated Ubuntu job. It uses `strict-native-selection.json` and `strict-native-coverage.csv`. `selection.json` and `promoted-selection.json` are frozen provenance and acquisition inputs; their older receipt and runner references are historical, not required downloads for this workflow. The source-control expectations preserve the fixture hashes and expected exits; machine-local historical logs are not part of this proposal.

The verifier uses the pinned AArch64 GNU/Linux release-wrapping profile with `panic=unwind`. The checker and tools run on an x86-64 Ubuntu host. No compiler archives or prebuilt verifier binaries are committed.

## Attribution and review boundary

The Rust source and snapshots retain the Rust Project's notices and MIT/Apache-2.0 terms. The source-built tool uses Anthony Gair's pinned [VeriFast base](https://github.com/tonygair/verifast/tree/c4b40d56ae6268422b56c8c5ab66d0aded177dc0); see [the MIT notice and source-delta description](tool-source-v5/README.md). [#847](https://github.com/model-checking/verify-rust-std/pull/847) is related prior work; this PR targets upstream `main` and is not stacked on it.

The generic VeriFast family is approved. This proposal asks reviewers whether the exact patched build and its supplemental certificates fit that approval or need a separate application. The hosted check must establish its own result. No reward or issue resolution is asserted here.
