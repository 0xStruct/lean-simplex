# lean-simplex

Machine-checked Lean 4 specification, proofs, and executable differential oracle for **Commonware Simplex BFT consensus** (`Notarize` / `Certify` / `Finalize` / `Nullify`), stake-weighted accountable safety, **stateful-XMSS (`lean_xmss`) WAL crash-recovery**, `batcher` transparency, `elector` rotation, and **partial-synchrony liveness**—dogfooded directly in `m1n4`.

Zero external dependencies (pure Lean 4), zero `sorry`s.

## Modules

| Module | Contents | Key Theorems |
|---|---|---|
| `LeanSimplex.Types` | `Proposal` (view, parentView, parentDigest, digest), domain-separated `Subject`, `SignedVote`, `ConflictEvidence`, `Validator` | `subject_notarize_ne_nullify`, `subject_finalize_ne_nullify`, `subject_notarize_ne_finalize` |
| `LeanSimplex.Quorum` | Stake-weighted `IsQuorum` (`> 2/3`), `ByzantineBound` (`≤ 1/3`), `interIds` | `accountable_quorum_overlap`, `quorum_intersection_honest`, `quorum_has_honest` |
| `LeanSimplex.Safety` | Asynchronous Commonware Simplex safety (`Notarize` / `Certify` / `Finalize` / `Nullify`, multi-view nullification skipping) & constructive slashing | `finalized_implies_no_nullification`, `notarization_unique_per_view`, `finalization_unique_per_view`, `chain_consistency`, `finalized_chain_comparable`, `accountable_safety_nullify_finalize`, `accountable_safety_conflicting_notarize` |
| `LeanSimplex.WalRecovery` | Executable per-replica `voter::Round` + WAL (`journal`) + stateful XMSS watermark state machine with arbitrary crashes | `ReplicaInv.runTrace`, `crash_safe_no_nullify_finalize`, `crash_safe_unique_notarize`, `crash_safe_xmss_slot_unique` |
| `LeanSimplex.Refinement` | End-to-end bridge from crash-prone executable `ReplicaState`s to global `Safety.HonestRules` | `refinement_honest_rules`, `end_to_end_crash_safe_consistency` |
| `LeanSimplex.Oracle` | Native executable differential oracle (`lean-simplex-oracle`) reading line-delimited events and emitting JSON | `--self-test` & stdin/stdout JSON-lines REPL |
| `LeanSimplex.Batcher` | Lazy-verification `batcher` anti-pollution, conflict detection, and round-robin `Elector` | `batcher_transparency`, `batcher_detects_nullify_finalize`, `batcher_detects_conflicting_notarize`, `roundRobin_elects_honest_in_window` |
| `LeanSimplex.Liveness` | Partial-synchrony (`GST`, `Δ`, `timerDuration > 3Δ`) timed execution and bounded finalization | `honest_validators_form_quorum`, `good_view_finalizes`, `eventual_finalization_after_gst` |

## Build & Self-Test

```bash
lake build
.lake/build/bin/lean-simplex-oracle --self-test
```
