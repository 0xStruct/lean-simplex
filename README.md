# lean-simplex

Machine-checked **Lean 4** formal specification, safety/liveness proofs, and native differential oracle for **Commonware Simplex BFT consensus** (`Notarize` / `Certify` / `Finalize` / `Nullify`), stake-weighted accountable safety, **stateful-XMSS (`lean_xmss`) WAL crash-recovery**, and four toggleable runtime optimizations.

* **Zero external Lean dependencies** (pure Lean 4 stdlib)
* **Zero `sorry`s, zero compiler warnings** (`lake build` — 26/26 jobs)
* **Dogfooded in `m1n4`** (`spec/M1n4/Consensus.lean` + Rust differential oracle tests + `SimplexOptFlags` benchmark suite)

---

## Module & Theorem Map

| Module | Scope | Key Machine-Checked Theorems |
|---|---|---|
| `LeanSimplex.Types` | Full `Proposal` (`view`, `parentView`, `parentDigest`, `digest`), domain-separated `Subject`, `SignedVote` (with `XmssSlot`), `ConflictEvidence`, `Validator` | `subject_notarize_ne_nullify`, `subject_finalize_ne_nullify`, `subject_notarize_ne_finalize` |
| `LeanSimplex.Quorum` | Stake-weighted `IsQuorum` (`> 2/3`), `ByzantineBound` (`≤ 1/3`), `interIds` | `stakeOf_inter_ge`, `accountable_quorum_overlap`, `quorum_intersection_honest`, `quorum_has_honest` |
| `LeanSimplex.Safety` | Asynchronous Commonware Simplex safety (`Notarize` / `Certify` / `Finalize` / `Nullify`, multi-view nullification skipping) & constructive slashing | `finalized_implies_no_nullification`, `notarization_unique_per_view`, `finalization_unique_per_view`, `chain_consistency`, `finalized_chain_comparable`, `accountable_safety_nullify_finalize`, `accountable_safety_conflicting_notarize` |
| `LeanSimplex.WalRecovery` | Executable per-replica `voter::Round`, write-before-send WAL and XMSS watermark with ordinary and minimal-WAL crash recovery | `ReplicaInv.runTrace`, `minimal_wal_preserves_xmss_watermark`, `minimal_wal_retains_signing_records`, `crash_safe_no_nullify_finalize`, `crash_safe_unique_notarize`, `crash_safe_xmss_slot_unique` |
| `LeanSimplex.Refinement` | End-to-end refinement from crash-prone executable `ReplicaState`s to global `Safety.HonestRules` | `refinement_honest_rules`, `end_to_end_crash_safe_consistency` |
| `LeanSimplex.Batcher` | Lazy-verification `batcher` anti-pollution, conflict detection, and round-robin `Elector` | `batcher_transparency`, `batcher_detects_nullify_finalize`, `batcher_detects_conflicting_notarize`, `roundRobin_elects_honest_in_window` |
| `LeanSimplex.Liveness` | Partial-synchrony (`GST`, `Δ`, `timerDuration > 3Δ`) timed execution & bounded finalization | `honest_validators_form_quorum`, `good_view_finalizes`, `eventual_finalization_after_gst` |
| `LeanSimplex.Optimizations` | Optimization flags and proofs for fast finalization, single-entry speculation, and pruning | `fast_path_blocks_nullification`, `fast_path_unique_per_view`, `pipelined_speculative_commit_eq`, `pipelined_speculative_rollback_safe`, `batcher_pruning_preserves_live_quorum` |
| `LeanSimplex.Reconfig` | Multi-epoch dynamic validator-set reconfiguration safety | `epoch_finalized_blocks_nullification`, `epoch_notarization_unique`, `multi_epoch_chain_consistency` |
| `LeanSimplex.VrfElector` | Agreement on the seed and leader derived from a notarized proposal and a common prior seed | `vrfElector_mem`, `vrf_notarized_seed_agreement`, `vrf_eventual_finalization_after_gst` |
| `LeanSimplex.Pipeline` | Depth-$k$ concurrent speculative execution with prefix-commit & partial rollback | `pipeline_push_preserves_inv`, `pipeline_commitHead_preserves_inv`, `pipeline_commitAll_eq_serial`, `pipeline_rollbackFrom_preserves_inv` |
| `LeanSimplex.Oracle` | Native compiled differential test oracle (`lean-simplex-oracle`) | `--self-test` & flushed JSON-lines stdin/stdout REPL |

---

## Quick Start

### 1. Build Library & Native Oracle
```bash
lake build
```

### 2. Run Oracle Self-Test
```bash
.lake/build/bin/lean-simplex-oracle --self-test
# lean-simplex-oracle self-test OK (emitted=3, next_xmss_slot=3)
```

### 3. Oracle Line Protocol (for Differential Testing)
Feed whitespace-delimited commands on `stdin`; each command flushes one JSON line on `stdout`:

```text
init <validator_id>
flags <minimal_wal_fsync> <fast_path_finalization> <pipelined_certify> <batcher_skip_pruning>
epoch <number>
notarize <view> <parent_view> <parent_digest> <digest>
certify <view> <parent_view> <parent_digest> <digest> <true|false>
finalize <view> <parent_view> <parent_digest> <digest>
nullify <view>
crash
```

Replica event responses report the new vote, signing watermark, replay-log length, fsync count, and speculative depth. This example shows a notarization with `pipelined_certify` enabled.

```json
{"emitted":{"kind":"notarize","signer":1,"view":1,"parent_view":0,"parent_digest":0,"digest":111,"slot":0},"next_xmss_slot":1,"wal_len":1,"total_emitted":1,"fsyncs":1,"speculative":true,"speculative_depth":1}
```

The following commands exercise the fast path and pruning. Configure the committee with distinct validator IDs and positive stakes, then submit votes that the test harness has already verified.

```text
committee <validator_id> <stake> [<validator_id> <stake> ...]
verified_vote <validator_id> notarize <view> <parent_view> <parent_digest> <digest>
verified_vote <validator_id> finalize <view> <parent_view> <parent_digest> <digest>
verified_vote <validator_id> nullify <view>
```

`verified_vote` reports the ordinary quorum, fast finalization or nullification, highest observed finalized view, and buffered vote count. With pruning enabled, the batcher drops votes below that finalized view and ignores further votes for those views.

---

## Dogfooding in `m1n4`

1. **Lean 4 Spec Integration:** `min4/spec/lakefile.lean` requires `lean-simplex` and instantiates `m1n4_simplex_end_to_end_safety` and `m1n4_accountable_nullify_finalize` in `min4/spec/M1n4/Consensus.lean`.
2. **Rust Differential Tests:** `min4/crates/m1n4-node/tests/simplex_oracle_differential.rs` drives `SimplexEngine` and Commonware’s 4-node deterministic simulator (`run_four_node_simplex_sim`) against `lean-simplex-oracle` with injected crashes:
   ```bash
   cargo test -p m1n4-node --test simplex_oracle_differential
   ```
3. **Toggleable Optimization Flags & Benchmarks (`SimplexOptFlags`):**
   ```bash
   cargo run --release -p m1n4-node --example simplex_bench -- \
     --views 50 --validators 6 --xmss --real-wal
   ```

   Production `--release` results with **real `lean_xmss` post-quantum signatures** and **real OS `File::sync_data()`** (zero simulated delays; `views=50`, `validators=6`):

   | Config | Wall ms | Blocks/s | Real `sync_data()` | `lean_xmss` Verifs | Skipped | Fast/Norm Fin | Live Buckets |
   |---|---:|---:|---:|---:|---:|---|---:|
   | `baseline` (all OFF) | 409.17 | 122 | 150 | 600 | 0 | 0/50 | 200 |
   | `+minimal_wal_fsync` | 280.80 | 178 | 100 | 600 | 0 | 0/50 | 200 |
   | `+fast_path_finalization` | 278.86 | 179 | 100 | 600 | 0 | 50/0 | 200 |
   | `+pipelined_certify` | 424.19 | 118 | 150 | 600 | 0 | 0/50 | 200 |
   | `+batcher_skip_pruning` | 420.31 | 119 | 150 | 500 | 100 | 0/50 | 4 |
   | **`all_on` (all 4 ON)** | **152.57** | **328** | **50** | **250** | **350** | **50/0** | **2** |

   * **2.68× faster wall-clock** (`409.17ms → 152.57ms`, **3.05 ms/block**), **3× fewer real disk `sync_data()` calls**, **58% fewer `lean_xmss` verifications**, and **100× smaller live bucket footprint**.
   * *Note on single-flag rows:* `+pipelined_certify` saves serial execution/DA latency (shown when `--certify-us` is non-zero or with real STF/DA work), and `+batcher_skip_pruning` compounds with `+fast_path_finalization` (skipping the entire `Finalize` round once `>4/5` `Notarize` fast-finalizes).

---

## Change History

See [CHANGELOG.md](CHANGELOG.md) for the full chronological record of commits, theorems, and `m1n4` dogfooding milestones.
