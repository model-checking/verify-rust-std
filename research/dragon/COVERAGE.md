# What the other submissions check

Reviewed on 2026-12-23. The question is whether a successful second-loop
addition with bit 1280 set in the rescaled upper margin has been **shown
reachable with the real arithmetic**. Merely admitting the input in a safety
proof does not show this. The input is (mant, minus, plus, exp, inclusive)
= (15, 1, 11, -1276, true), with a 32-byte buffer.

I searched public PRs for flt2dec and Challenge 28, compared each fetched
head against [the recorded revisions](heads.tsv) and inspected the Dragon
harnesses, stubs, contracts and trust lists. No explicit reachability check
for this property was found in the eight heads. This is a scoped source
review. It does not establish priority or re-run any competing verifier.

| PR | Input and arithmetic scope |
|---|---|
| [596](https://github.com/model-checking/verify-rust-std/pull/596) | dragon.rs:604–615,657. arbitrary_small_decoded limits exp to [-8,8] and plus to 1 or 2. Big32x40::add is stubbed at 648. |
| [601](https://github.com/model-checking/verify-rust-std/pull/601) | dragon.rs:2276–2283. The shortest scaling contract excludes both this exponent and margin. The separate check_add_model_agrees at 662 assumes **both** input sizes below capacity. |
| [606](https://github.com/model-checking/verify-rust-std/pull/606) | dragon.rs:508–516. exp in [-1076,971], plus in {1,2}. Lines 445,546 substitute addition. |
| [760](https://github.com/model-checking/verify-rust-std/pull/760) | mod.rs:770 and dragon.rs:452,514–534. The exact input and buffer length are in the symbolic domain. Addition, comparison and scaling are abstracted. This can cover caller safety but does not prove the concrete high bit is reached. |
| [818](https://github.com/model-checking/verify-rust-std/pull/818) | Closed predecessor. dragon.rs:478–490,592–603. Arbitrary Decoded permits the tuple, buffer capped at MAX_SIG_DIGITS + 1, so 32 bytes is excluded. BIG_STUBS replaces arithmetic. A shorter valid buffer can still exercise the same two digits. |
| [819](https://github.com/model-checking/verify-rust-std/pull/819) | dragon.rs:631–642. exp in [-1076,971], fixed MAX_SIG_DIGITS buffer, BIG_STUBS. |
| [847](https://github.com/model-checking/verify-rust-std/pull/847) | verifast-proofs/core/num/flt2dec/verified/num/imp/flt2dec/strategy/dragon.rs:692. The borrow contract does not exclude the tuple. trusted_fns.txt explicitly trusts Big64x20::add. |
| [850](https://github.com/model-checking/verify-rust-std/pull/850) | verifast-proofs/core/num/imp/flt2dec/IMPORT_TRUST_LEDGER.md, Big64x20::add row. The trusted model restores frames with arbitrary receiver digits. No addition result theorem. No claim here that its safety spec excludes the tuple. |

Kani paths above are relative to library/core/src/num/imp/flt2dec
(or library/core/src/num/flt2dec in 596 and 606), with dragon.rs under
strategy/. The synthetic case lies outside the built-in float domain.
It does not by itself contradict a proof restricted to that domain.
