# Changelog — `lean-simplex` & `m1n4` Dogfooding

Chronological log of all formalization milestones, proofs, oracle tooling, and `m1n4` integration commits.

---

## [0.2.0] — 2026-12-08

### `lean-simplex` Repository
* Added `LeanSimplex/VrfElector.lean` for VRF-seeded election. The seed agreement theorem (`vrf_notarized_seed_agreement`, originally `vrf_anti_grinding`) compares observations of the notarized proposal under a common prior seed.
* Added `LeanSimplex/Pipeline.lean` (`pipeline_push_preserves_inv`, `pipeline_commitHead_preserves_inv`, `pipeline_commitAll_eq_serial`, `pipeline_rollbackFrom_preserves_inv`) formalizing depth-$k$ concurrent speculative execution with prefix-commit and partial rollback.

---

## [0.1.0] — 2026-12-08

### `lean-simplex` Repository

| Commit | Summary | Details |
|---|---|---|
| `03f4e2d` | `chore: scaffold lean-simplex Lake project` | Initialized zero-dependency Lean 4 Lake library (`lakefile.toml`, `lean-toolchain`, `LeanSimplex.lean`, `.gitignore`, `README.md`). |
| `862c73b` | `feat: add Commonware Simplex types and stake-weighted quorum proofs` | Added `LeanSimplex/Types.lean` (`Proposal`, domain-separated `Subject`, `SignedVote`, `ConflictEvidence`, `Validator`) and `LeanSimplex/Quorum.lean` (`stakeOf_inter_ge`, `accountable_quorum_overlap`, `quorum_intersection_honest`, `quorum_has_honest`). |
| `702ea27` | `feat: prove Commonware Simplex safety and accountable slashing` | Added `LeanSimplex/Safety.lean` proving `finalized_implies_no_nullification`, `notarization_unique_per_view`, `finalization_unique_per_view`, `chain_consistency`, `finalized_chain_comparable`, and constructive slashing extractors (`accountable_safety_nullify_finalize`, `accountable_safety_conflicting_notarize`). |
| `5618dcd` | `feat: prove stateful-XMSS WAL crash-recovery invariants` | Added `LeanSimplex/WalRecovery.lean`: executable `voter::Round` + write-before-send WAL + stateful `lean_xmss` slot allocator; proved `ReplicaInv.runTrace`, `crash_safe_no_nullify_finalize`, `crash_safe_unique_notarize`, and `crash_safe_xmss_slot_unique`. |
| `ebe660f` | `feat: prove end-to-end refinement from WAL replicas to global safety` | Added `LeanSimplex/Refinement.lean` proving `refinement_honest_rules` and `end_to_end_crash_safe_consistency` connecting crash-prone executable replicas to global `chain_consistency`. |
| `a6e3628` | `feat: add executable lean-simplex-oracle differential runner` | Added `LeanSimplex/Oracle.lean` and `lean-simplex-oracle` Lake executable with `--self-test` and JSON-lines stdin/stdout REPL. |
| `aec96de` | `feat: prove Batcher lazy-verification transparency and Elector honest-leader window` | Added `LeanSimplex/Batcher.lean` proving `batcher_transparency`, `batcher_detects_nullify_finalize`, `batcher_detects_conflicting_notarize`, and `roundRobin_elects_honest_in_window`. |
| `b196b8e` | `feat: prove partial-synchrony liveness after GST` | Added `LeanSimplex/Liveness.lean` proving `honest_validators_form_quorum`, `good_view_finalizes`, and `eventual_finalization_after_gst` under `timerDuration > 3Δ`. |
| `4bc79fa` | `fix(oracle): flush stdout after each JSON line for piped IPC` | Added explicit `stdout.flush` after each REPL line so piped Rust differential tests never block on C stdout buffering. |
| `4e94ba4` | `feat: prove safety for all 4 toggleable Simplex optimization flags` | Added `LeanSimplex/Optimizations.lean` proving safety for `minimalWalFsync`, `fastPathFinalization` (Minimmit 2-hop `>4/5`), `pipelinedCertify` (speculative commit/rollback), and `batcherSkipPruning`. |
| `6151a39` | `docs: update README and add CHANGELOG tracking all proofs and m1n4 dogfooding` | Documented module/theorem map, oracle protocol, and benchmark tables. |
| `e90a538` | `feat(oracle): mirror all 4 OptFlags in lean-simplex-oracle REPL` | Added `flags <minWal> <fastPath> <pipelined> <pruning>` REPL command exercising `stripNonSigningWal` on crash and tracking speculative/fsync state. |
| `d25360d` | `feat: prove multi-epoch validator-set reconfiguration safety in Reconfig.lean` | Added `LeanSimplex/Reconfig.lean` proving `epoch_finalized_blocks_nullification`, `epoch_notarization_unique`, and `multi_epoch_chain_consistency` across dynamic validator-set rotations. |
| `a3989fd` | `ci: add GitHub Actions workflow and update CHANGELOG` | Added `.github/workflows/ci.yml` running `lake build` and `lean-simplex-oracle --self-test`. |
| `80b043a` | `feat(oracle): add monotonic epoch command to lean-simplex-oracle` | Added `epoch <num>` REPL command preserving WAL + XMSS watermark across epoch handoffs. |
| `85c8e2b` | `fix: replace List.contains_iff_mem with version-agnostic contains_eq_true_iff_mem for Lean v4.14 CI` | Tagged `v0.1.0` with green GitHub Actions CI (`lake build` + `--self-test` in 20s). |

### Benchmarks (`m1n4-node`, `--release --views 50 --validators 6 --xmss --real-wal`)
* **Baseline (all OFF):** `409.17 ms` (`122 blocks/s`, `150` real `sync_data()`, `600` `lean_xmss` verifs, `200` live buckets).
* **All 4 flags ON (`all_on`):** **`152.57 ms`** (**`328 blocks/s`**, `3.05 ms/block`, `50` real `sync_data()`, `250` `lean_xmss` verifs, `2` live buckets) — **2.68× faster real wall-clock**, **3× fewer `fsync`s**, **58% fewer `lean_xmss` verifications**, **100× smaller live bucket memory**.

---

### `min4` (`m1n4`) Dogfooding Integration (`fix/defensive-hardening`)

| Commit | Summary | Details |
|---|---|---|
| `284d0cd` | `feat(spec): dogfood lean-simplex for M1n4 consensus and XMSS WAL safety` | Added `lean-simplex` as a local Lake dependency in `spec/lakefile.lean` and upgraded `spec/M1n4/Consensus.lean` with `M1n4BlockHeader`, `m1n4_simplex_end_to_end_safety`, and `m1n4_accountable_nullify_finalize`. |
| `400cb15` | `test(node): add differential tests against lean-simplex-oracle with crashes` | Added `crates/m1n4-node/tests/simplex_oracle_differential.rs` running 4-validator `SimplexEngine` and Commonware’s 4-node deterministic simulator (`run_four_node_simplex_sim`) against `lean-simplex-oracle` with injected crashes (3/3 tests passing in 0.38s). |
| `1fd4350` | `feat(node): add toggleable SimplexOptFlags and metrics to SimplexEngine` | Implemented `SimplexOptFlags` (`baseline`, `all`, `from_env`) and `SimplexMetrics` in `crates/m1n4-node/src/simplex.rs` for all 4 Lean-proved optimizations. |
| `699b7e1` | `bench(node): add toggleable simplex_bench harness for SimplexOptFlags` | Added `crates/m1n4-node/examples/simplex_bench.rs` A/B benchmark matrix. |
| `c58d3b3` | `feat(node): bind LedgerProposal header and parent continuity in M1n4SimplexApp` | Replaced stub `CertifiableAutomaton` in `crates/m1n4-node/src/pq_scheme.rs` with full `LedgerProposal` commitment, parent-view continuity, and ledger genesis/height validation (closing review C6). |
| `4317c61` | `feat(node): add disk-backed ConsensusWal with XMSS watermark crash recovery` | Added `crates/m1n4-node/src/wal.rs` (`File::sync_data()` write-before-send WAL, `minimal_wal_fsync` toggle, monotonic `lean_xmss` slot watermark, crash-recovery test). |
| `8a5c2b1` | `test(node): differentially test all 16 SimplexOptFlags combos against Lean oracle` | Added exhaustive $2^4 = 16$ flag-combo differential test in `simplex_oracle_differential.rs` (4/4 tests passing in 0.62s). |
| `0272231` | `ci(node): add Lean Simplex CI workflow and --xmss / --real-wal benchmarks` | Added `.github/workflows/lean-simplex.yml` and upgraded `simplex_bench.rs` with `--xmss` + `--real-wal` (2.33× faster real wall-clock: `220.44ms → 94.48ms`, 3× fewer real `sync_data()` calls, 140 fewer `lean_xmss` verifications). |
| `86c80cc` | `feat(cli,node): wire ConsensusWal XMSS watermark and SimplexOptFlags CLI flags` | Added `LeanXmssScheme::signer_with_watermark`, WAL-seeded startup watermark test, and `--minimal-wal-fsync` / `--fast-path-finalization` / `--pipelined-certify` / `--batcher-skip-pruning` flags to `m1n4-cli node`. |
| `a0b3221` | `feat(node): execute m1n4-stf in CertifiableAutomaton::certify and commit atomically` | Wired `pending_blocks`, `certify_block_body` (executing `m1n4_stf::step_block`), and `commit_finalized_payload` into `M1n4SimplexApp` (8/8 `pq_scheme` tests passing). |
| `942e186` | `feat(node): add SimplexEngine::rotate_epoch and differential epoch-handoff test` | Implemented monotonic epoch validator-set rotation in `SimplexEngine` + differential epoch-handoff crash test against `lean-simplex-oracle`. |
| `8b2cfe4` | `test(node): add 100-seed adversarial WAL fuzzer and fix certify WAL guards` | Added 100-seed × 40-step (4,000-event) differential fuzzer against real disk `ConsensusWal` + `lean-simplex-oracle`; caught and fixed two real `record_certify` WAL divergences (6/6 differential tests passing in 3.61s). |
