# Trusted base for the two Zip proofs

The proof checks the general `ZipImpl::size_hint` at lines 228–242 and the `TrustedLen` implementation of `SpecFold::spec_fold` at lines 728–757. The first takes the minimum lower bound and computes the minimum available upper bound in all four cases and passes the safe shared-reference prototype check. The second establishes the precondition of both unchecked unwraps for generic iterators, accumulator and callback. Each iteration consumes one unit of each budget. An empty batch performs no unwrap. A saturated batch can return to the outer loop, including indefinitely. [Original bodies](original/zip.rs) · [Proof bodies and fifteen proved lemmas](verified/zip.rs)

The crate roots match byte-for-byte. The local `iter::Iterator` mirrors the interfaces needed by this copy because the sysroot's unchecked iterator method names its own `TrustedRandomAccessNoCoerce` marker. Native refinement compares both function bodies under the same wrapper with debug assertions on and off. The smoke proof instantiates the fold on two local `Option<usize>` countdowns with finite and over-`usize::MAX` lengths. Native tests exercise both folds, the first `None` to `Some` transition and public `Iterator::fold` on non-random-access `Range<u128>`. [Crate root](original/lib.rs) · [Callers and tests](verified/smoke.rs)

## Added contracts and assumptions

The table covers every external function contract and bodyless lemma in the two headers. The compiler, VeriFast symbolic execution and solver, and the stock Rust prelude and standard contracts are also trusted. The proof uses the stock range iterator, `Option::unwrap_unchecked`, `FnMut::call_mut` and drop contracts. The runner compares the complete `bin/rust` tree with stock. [Iterator header](verified/iter_ext.rsspec) · [Minimum header](verified/std_ext.rsspec)

| Entry | Interpretation and evidence |
| --- | --- |
| `Iterator::size_hint` | A shared observation returns an owned pair of bounds, the lifetime token and a linear witness for the observed origin. The represented upper budget fits in a `usize`. This permits interior mutation and requires no exact-length property of an ordinary iterator. |
| `begin_hint_borrow` | Starting from full borrow content for one place and a live lifetime under the required atomic mask creates a full borrow and its matching end token. The abstract end-content key ties the token to the lifetime, thread, type and place. |
| `end_borrow_with_hint` | One atomic step consumes that end token and the corresponding witness after the lifetime dies. It returns the current value at the place and a budget for that value. Minting requires compiler evidence for this crate's `iter::TrustedLen`. M13 tests a plain iterator, a foreign same-name trait and a positive local control. |
| `Iterator::next` | In ordinary ownership mode it returns an owned option. In budget mode a normal return with positive credit must be `Some` and consumes one credit. At zero it restores ordinary ownership. This is the lower-bound consequence of the unsafe exact-length contract. M1–M8 exercise both sides, exhaustion and batching. |
| `release_budget` | Consumes a linear budget and returns ordinary ownership of the same iterator value and thread. The proof uses it at each batch boundary. |
| `close_tuple_2_own` | Combines the ownership of both fields into ownership of their product. The stock prelude specifies pair sharing and supplies tuple ownership rules for arities zero and four. An empty proof body lacks pair ownership, and opening the pair ownership definition reports `No such predicate instance`. This product introduction remains an external lemma. |
| `ZipImpl::size_hint` | The contract bridges the trait call at line 736 to the directly proved default body. Its caller supplies the specialization-domain guard. The `Zip` instance of its postcondition returns both field witnesses and their minima. Reviewing the private impl set below is part of accepting this bridge. M8-size_hint changes the computed minimum and fails in the body. |
| `std::cmp::min::<usize>` | Returns the smaller unsigned value and cannot unwind for this primitive ordering. The header specializes only the concrete `usize` operation. |

The iterator header has 92 lines, three function contracts and four external lemmas. The minimum header has eight lines and one function contract.

The opaque `hint_witness`, `Budget` and `hint_end_content` have their meaning through the operations above. `iterator_state` selects ordinary ownership or a budget. `budget_of` maps `Some(n)` to `n` and `None` to `usize::MAX`. `non_tra_zip_domain` negates the conjunction of the two local marker facts. The open `zip_hint_post` type predicate has a concrete `Zip` definition in the proof. The pure lemma `opt_min_le_both` proves the batch bound for each iterator by cases.

**Non-interference and closed-wrapper assumptions.** The exact-length guarantee for a normally returning `TrustedLen` iterator is a semantic obligation of its unsafe implementation. The model assumes that during the `size_hint` borrow no shared-reference interior mutation alters an iterator's remaining length, that observing `b` preserves the availability witnessed for `a`, and that operations on the other iterator or the callback preserve any outstanding budget. The lifetime protocol prevents reuse of a spent witness. Establishing this non-interference property for arbitrary shared interior state remains outside the proof. Because `original/lib.rs` keeps `mod iter` private and closed to downstream crates, both `iter::TrustedLen` and `iter::adapters::zip::TrustedRandomAccessNoCoerce` satisfy the exporter's closed faithful-trait check (and stock VeriFast's `ManuallyDrop`/`UnsafeCell` type erasure remains outside the trait-evidence relation). M12 checks that a fresh lemma cannot derive `false` in this environment. M12-erased, M12-erased-pos and M12-tuple check negative/positive erasure forgery and `std_tuple_5_` type-identity collisions. These are falsification tests with finite coverage. [Rust's unsafe trait contract](../../../../../library/core/src/iter/traits/marker.rs#L37-L67)

**Unwind coverage.** Verification uses `-ignore_unwind_paths` and establishes partial correctness on normal paths. Removing it in either debug mode stops in the `size_hint` safety proof at `open Zip_zip_hint_post` with `No matching heap chunks` for that postcondition. Panic cleanup and termination of an infinite iterator remain open.

## Specialization domain

At line 256 the default `fold` forwards its original arguments directly to private `SpecFold::spec_fold`. A pair of `TrustedRandomAccessNoCoerce` iterators selects the overriding `fold` at line 292. On the remaining domain, the other `size_hint` bodies at lines 268 and 352 cannot apply. The reviewed impl set therefore gives the shared-reference call at line 736 the postcondition proved at line 228. Changes to this impl set require reviewing the trait contract again. [Default and overriding folds](original/zip.rs#L252-L323) · [Private fold call](original/zip.rs#L728-L757)

The exporter's `closed_methods::certificate` checks visibility, dynamic and external exposure, MIR uses including promotions, and source uses that disappear from MIR. Annotated callers must resolve to local checked implementations. The one unannotated forwarder must preserve argument order and values, return the call result directly, and have a matching child override in rustc's specialization graph with admissible additional bounds. VeriFast checks the target's safe prototype with the certified domain and checks its entire explicit contract and body. M14 separately tests an unchecked caller, a function item, public visibility, a changed forwarder and a strengthened contract. M15 adds a concrete marker impl and rejects the smoke call. The independent dispatch control checks that a generic caller cannot acquire the result of a default method when a narrower override exists. [Executable rejection tests](../zip.rs-negative/verify.sh)

## Tool changes and upstream split

The patch is against `verifast/verifast` commit `f76012fb518703b1d98e243ac4f487f16877cfcb`. Counts refer to unified-diff hunks and changed source lines. [Patch](verifast-patches/minimal.patch)

| File under `src/` | Hunks | Added | Deleted |
| --- | ---: | ---: | ---: |
| `frontend/ast.ml` | 4 | 6 | 3 |
| `frontend/ocaml_expr_of_ast.ml` | 1 | 1 | 1 |
| `frontend/verifast0.ml` | 1 | 1 | 1 |
| `refinement_checker/refinement_checker.ml` | 18 | 47 | 11 |
| `rust_frontend/vf_mir/vf_mir.capnp` | 7 | 29 | 0 |
| `rust_frontend/vf_mir_exporter/src/lib.rs` | 10 | 645 | 3 |
| `rust_frontend/vf_mir_translator/rust_parser.ml` | 1 | 2 | 2 |
| `rust_frontend/vf_mir_translator/vf_mir_translator.ml` | 19 | 74 | 106 |
| `verifast.ml` | 1 | 6 | 1 |
| `verifast1.ml` | 7 | 13 | 7 |
| `verify_expr.ml` | 1 | 1 | 1 |
| **Total** | **70** | **825** | **136** |

The four proposed upstream changes can be reviewed independently.

1. **RC-1** carries the defining crate and local parts of `DefPathHash` through alias types and projection clauses. The refinement checker compares projection identities and arguments and rejects unsupported alias kinds. M11 uses same-name definitions from two crates on both comparison paths.
2. **VF-1 and VF-2** fix repeated type-variable matching, use `ty::Instance::try_resolve` in the caller's typing environment and select checked local MIR bodies by index. Preserve external specializations and give external headers their stock standard-library dependency. Exercise the generic dispatch control, `raw_vec` and `linked_list`.
3. **VF-3** propagates rustc's associated-item `Sized` evidence and normalized projections. Keep evidence separate from type identity. Register positive and definite negative local trait bounds only for closed faithful traits and faithfully represented types. Exercise the sized and unsized projections, M12-erased, M12-erased-pos, M12-tuple, M13 and M15.
4. **VF-4** introduces the closed-private-method certificate and its guarded prototype check. Submit it with the forwarder, escape and contract-strengthening controls from M14.

## Running locally and in CI

Use `bash verify.sh` here and `bash ../zip.rs-negative/verify.sh` for rejection tests. The repository CI scripts run the stock alloc proofs first. Zip uses an isolated Linux x86-64 build with `nightly-2026-09-25`. Set `CARGO_NET_OFFLINE=true` to require cached inputs. `VERIFAST_SRC`, `VFDEPS_DIR`, `CAPNPC_OCAML_DECODER_SRC` and `VERIFAST_STOCK_HOME` override input locations. The standalone builder accepts `ZIP_VERIFAST_BUILD_ROOT` and an optional output name. With network access it can fetch the pinned commits and verify the release archives against their SHA256 digests. [Builder](build-verifast.sh)

Locally supplied binaries and dependency caches are trusted inputs. `ZIP_VERIFAST_HOME` selects an existing patched package. `ZIP_VERIFAST_CACHE` enables a build-script and patch hash keyed cache with a per-key lock. Otherwise the runner builds in a disposable directory under `TMPDIR`. Set `ZIP_VERIFY_LOG_DIR` to retain the per-command evidence. [Verification runner](verify.sh)
