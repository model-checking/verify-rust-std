# Reverse-scan supporting proof

These are supplemental certificates for the scoped byte-slice reverse scan, not inputs to the VeriFast CI proof. `ArbitraryCallback.lean` checks the bounds result for arbitrary per-visit decisions (including invocation unwind). `ReverseScan.lean` and `ExactCallbackBridge.lean` separately check the fixed non-nine predicate and the exact result under the cursor abstraction. The primary VeriFast proof imports **only** the normal bounds guarantee from this path, not fixed predicate semantics for arbitrary `FnMut` callbacks.

Recheck with Lean 4.34.1:

```sh
lean -o ReverseScan.olean ReverseScan.lean
lean -o ArbitraryCallback.olean ArbitraryCallback.lean
LEAN_PATH=. lean ExactCallbackBridge.lean
```

The Rust-to-model step still assumes a valid live shared slice for nonempty input, the pinned iterator representation, and ownership/provenance rules. An empty slice may use an aligned non-null sentinel and takes the no-read path. See the [trust ledger](../IMPORT_TRUST_LEDGER.md).
