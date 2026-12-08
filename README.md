# lean-simplex

Machine-checked Lean 4 specification and proofs for **Commonware Simplex BFT consensus** (`Notarize` / `Certify` / `Finalize` / `Nullify`), stake-weighted accountable safety, and **stateful-XMSS (`lean_xmss`) WAL crash-recovery**—designed to dogfood directly with `m1n4`.

Zero external dependencies (pure Lean 4 `v4.14.0`), zero `sorry`s.

## Modules

| Module | Contents | Key Theorems |
|---|---|---|
| `LeanSimplex.Types` | `Proposal` (view, parentView, parentDigest, digest), domain-separated `Subject`, `SignedVote`, `ConflictEvidence`, `Validator` | `subject_notarize_ne_nullify`, `subject_finalize_ne_nullify`, `subject_notarize_ne_finalize` |
| `LeanSimplex.Quorum` | Stake-weighted `IsQuorum` (`> 2/3`), `ByzantineBound` (`≤ 1/3`), `interIds` | `accountable_quorum_overlap`, `quorum_intersection_honest`, `quorum_has_honest` |
| `LeanSimplex.Safety` | Asynchronous Commonware Simplex safety (`Notarize` / `Certify` / `Finalize` / `Nullify`, multi-view nullification skipping) & constructive slashing | `finalized_implies_no_nullification`, `notarization_unique_per_view`, `finalization_unique_per_view`, `chain_consistency`, `finalized_chain_comparable`, `accountable_safety_nullify_finalize`, `accountable_safety_conflicting_notarize` |
| `LeanSimplex.WalRecovery` | Executable per-replica `voter::Round` + WAL (`journal`) + stateful XMSS watermark state machine with arbitrary crashes | `ReplicaInv.runTrace`, `crash_safe_no_nullify_finalize`, `crash_safe_unique_notarize`, `crash_safe_xmss_slot_unique` |

## Build

```bash
lake build
```

## Dogfooding in `m1n4`

Add `lean-simplex` as a local Lake dependency in `min4/spec/lakefile.lean` (or `lakefile.toml`) and instantiate `Proposal` / `ReplicaState` with `M1n4` block commitments and `LeanXmssScheme` watermarks.
