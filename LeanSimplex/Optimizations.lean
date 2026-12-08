import LeanSimplex.Types
import LeanSimplex.Quorum
import LeanSimplex.Safety
import LeanSimplex.WalRecovery
import LeanSimplex.Batcher

namespace LeanSimplex

/-! ### Toggleable Simplex Optimization Flags & Safety Proofs

Proves that all four runtime-speed optimizations (toggleable via `SimplexOptFlags` in
`m1n4-node`) preserve BFT safety, crash-recovery / stateful-XMSS invariants, and quorum
transparency:

1. `minimalWalFsync`: Only `fsync` signing WAL records (`notarize`, `finalize`, `nullify`);
   skip persisting reconstructible `certify` records.
2. `fastPathFinalization`: Minimmit-style 2-hop super-quorum finalization (`> 4/5` stake
   under `≤ 1/5` Byzantine stake).
3. `pipelinedCertify`: Speculative execution on `Notarize` (2 hops) with clean commit on
   `Finalize` or rollback on `Nullify`.
4. `batcherSkipPruning`: Skip verification on already-decided views and prune buckets for
   views `< finalizedView`. -/

/-- Mirror of Rust `SimplexOptFlags` for switching optimizations on/off and benchmarking. -/
structure OptFlags where
  minimalWalFsync      : Bool := false
  fastPathFinalization : Bool := false
  pipelinedCertify     : Bool := false
  batcherSkipPruning   : Bool := false
  deriving Repr, BEq, DecidableEq

/-! ### Optimization 1: Minimal WAL `fsync`s -/

/-- Strip non-signing (`certify`) records from a WAL, retaining only records that consume an
    XMSS signing slot (`notarize`, `finalize`, `nullify`). -/
def stripNonSigningWal : List WalRecord → List WalRecord
  | [] => []
  | r :: rs =>
    match r.xmssSlot? with
    | some _ => r :: stripNonSigningWal rs
    | none   => stripNonSigningWal rs

/-- Theorem 1a (Minimal WAL Watermark Preservation):
    Eliding `fsync` on non-signing (`certify`) WAL records produces the EXACT same recovered
    `walNextSlot` watermark after a crash. -/
theorem minimal_wal_preserves_xmss_watermark (wal : List WalRecord) :
    walNextSlot (stripNonSigningWal wal) = walNextSlot wal := by
  induction wal with
  | nil => rfl
  | cons r rs ih =>
    simp only [stripNonSigningWal, walNextSlot]
    cases hr : r.xmssSlot? with
    | none =>
      exact ih
    | some s =>
      simp only [walNextSlot, hr, ih]

/-- Theorem 1b (Minimal WAL Preserves All Signing Records):
    Every signing record in `wal` is retained in `stripNonSigningWal wal`, so crash recovery
    still blocks `ConflictingNotarize`, `ConflictingFinalize`, `NullifyFinalize`, and XMSS reuse. -/
theorem minimal_wal_retains_signing_records (wal : List WalRecord) (r : WalRecord) (s : XmssSlot)
    (hMem : r ∈ wal) (hSlot : r.xmssSlot? = some s) :
    r ∈ stripNonSigningWal wal := by
  induction wal with
  | nil => cases hMem
  | cons a as ih =>
    simp only [stripNonSigningWal]
    cases hMem with
    | head =>
      rw [hSlot]
      exact List.Mem.head _
    | tail _ hTail =>
      cases ha : a.xmssSlot? with
      | none => exact ih hTail
      | some _ => exact List.Mem.tail _ (ih hTail)

/-! ### Optimization 2: 2-Hop Fast-Path Finalization (Minimmit-Style Super-Quorum) -/

/-- Fast-path 2-hop finalization quorum: strictly more than 4/5 of total stake (`> 4T/5`). -/
def IsFastQuorum (vals : List Validator) (signers : List ValidatorId) : Prop :=
  5 * stakeOf vals signers > 4 * totalStake vals

/-- Fast-path nullification quorum: strictly more than 2/5 of total stake (`> 2T/5`). -/
def IsFastNullQuorum (vals : List Validator) (signers : List ValidatorId) : Prop :=
  5 * stakeOf vals signers > 2 * totalStake vals

/-- Fast-path BFT assumption (Minimmit): Byzantine stake is at most 1/5 of total stake (`≤ T/5`). -/
def FastByzantineBound (vals : List Validator) (byz : List ValidatorId) : Prop :=
  5 * stakeOf vals byz ≤ totalStake vals

/-- A proposal `p` is fast-finalized in 2 hops when `Notarize(p)` reaches a `> 4/5` super-quorum. -/
def IsFastFinalized (H : VoteHistory) (vals : List Validator) (p : Proposal) : Prop :=
  ∃ signers : List ValidatorId,
    IsFastQuorum vals signers ∧
    ∀ id, signers.contains id = true → H.votedNotarize id p

/-- A view `h` is fast-nullified when `Nullify(h)` reaches a `> 2/5` quorum. -/
def IsFastNullified (H : VoteHistory) (vals : List Validator) (h : View) : Prop :=
  ∃ signers : List ValidatorId,
    IsFastNullQuorum vals signers ∧
    ∀ id, signers.contains id = true → H.votedNullify id h

/-- Theorem 2a (Fast-Path Quorum Intersection):
    Under `FastByzantineBound` (`≤ T/5`), any `> 4/5` fast-finalization quorum and any `> 2/5`
    nullification quorum intersect in at least one honest validator. -/
theorem fast_quorum_intersects_null_honest
    (vals : List Validator) (byz sFast sNull : List ValidatorId)
    (hByz : FastByzantineBound vals byz)
    (hqFast : IsFastQuorum vals sFast) (hqNull : IsFastNullQuorum vals sNull) :
    ∃ v ∈ vals, sFast.contains v.id = true ∧ sNull.contains v.id = true ∧ byz.contains v.id = false := by
  have hge := stakeOf_inter_ge vals sFast sNull
  unfold IsFastQuorum at hqFast
  unfold IsFastNullQuorum at hqNull
  unfold FastByzantineBound at hByz
  have hgt : stakeOf vals (interIds sFast sNull) > stakeOf vals byz := by omega
  obtain ⟨v, hvMem, hvInter, hvHon⟩ := exists_honest_of_stake_gt vals (interIds sFast sNull) byz hgt
  rw [contains_interIds, Bool.and_eq_true] at hvInter
  exact ⟨v, hvMem, hvInter.1, hvInter.2, hvHon⟩

/-- Theorem 2b (2-Hop Fast-Path Safety):
    When honest validators treat `Notarize(p)` and `Nullify(p.view)` as mutually exclusive
    (Minimmit voting rule), a 2-hop fast-finalized proposal can NEVER coexist with a
    nullification in the same view. -/
theorem fast_path_blocks_nullification
    {H : VoteHistory} {vals : List Validator} {byz : List ValidatorId}
    (hByz : FastByzantineBound vals byz)
    (hMutex : ∀ id p, byz.contains id = false → H.votedNotarize id p → H.votedNullify id p.view → False)
    {p : Proposal} (hFast : IsFastFinalized H vals p) (hNull : IsFastNullified H vals p.view) :
    False := by
  obtain ⟨sFast, hqFast, hvFast⟩ := hFast
  obtain ⟨sNull, hqNull, hvNull⟩ := hNull
  obtain ⟨v, _, hInFast, hInNull, hHon⟩ :=
    fast_quorum_intersects_null_honest vals byz sFast sNull hByz hqFast hqNull
  exact hMutex v.id p hHon (hvFast v.id hInFast) (hvNull v.id hInNull)

/-- Theorem 2c (Fast-Path Uniqueness):
    At most one proposal can be 2-hop fast-finalized in any view under `FastByzantineBound`. -/
theorem fast_path_unique_per_view
    {H : VoteHistory} {vals : List Validator} {byz : List ValidatorId}
    (hByz : FastByzantineBound vals byz)
    (hUnique : ∀ id p₁ p₂, byz.contains id = false →
      H.votedNotarize id p₁ → H.votedNotarize id p₂ → p₁.view = p₂.view → p₁ = p₂)
    {p₁ p₂ : Proposal}
    (hFast₁ : IsFastFinalized H vals p₁) (hFast₂ : IsFastFinalized H vals p₂)
    (hView : p₁.view = p₂.view) :
    p₁ = p₂ := by
  obtain ⟨s₁, hq₁, hv₁⟩ := hFast₁
  obtain ⟨s₂, hq₂, hv₂⟩ := hFast₂
  have hge := stakeOf_inter_ge vals s₁ s₂
  unfold IsFastQuorum at hq₁ hq₂
  unfold FastByzantineBound at hByz
  have hgt : stakeOf vals (interIds s₁ s₂) > stakeOf vals byz := by omega
  obtain ⟨v, _, hvInter, hHon⟩ := exists_honest_of_stake_gt vals (interIds s₁ s₂) byz hgt
  rw [contains_interIds, Bool.and_eq_true] at hvInter
  exact hUnique v.id p₁ p₂ hHon (hv₁ v.id hvInter.1) (hv₂ v.id hvInter.2) hView

/-! ### Optimization 3: Pipelined `Certify` & Speculative Execution Rollback -/

/-- Speculative execution pipeline state parameterized over an abstract application state `S`. -/
structure SpecPipeline (S : Type) where
  committed   : S
  speculative : Option (Proposal × S) := none
  deriving Repr, BEq

/-- Speculatively execute `exec` upon `Notarize(p)` (2 hops). -/
def SpecPipeline.onNotarize {S : Type} (exec : S → Proposal → S)
    (st : SpecPipeline S) (p : Proposal) : SpecPipeline S :=
  { st with speculative := some (p, exec st.committed p) }

/-- Commit the pre-computed speculative state on `Finalize(p)` (falling back to `exec` on miss). -/
def SpecPipeline.onFinalize {S : Type} (exec : S → Proposal → S)
    (st : SpecPipeline S) (p : Proposal) : SpecPipeline S :=
  match st.speculative with
  | some (sp, s') =>
    if decide (sp = p) then { committed := s', speculative := none }
    else { committed := exec st.committed p, speculative := none }
  | none =>
    { committed := exec st.committed p, speculative := none }

/-- Discard speculative state cleanly upon `Nullify`. -/
def SpecPipeline.onNullify {S : Type} (st : SpecPipeline S) : SpecPipeline S :=
  { st with speculative := none }

/-- Theorem 3a (Speculative Commit Equivalence):
    Speculatively executing on `Notarize(p)` and committing on `Finalize(p)` yields the EXACT
    same committed state as serial execution `exec st.committed p`. -/
theorem pipelined_speculative_commit_eq {S : Type} (exec : S → Proposal → S)
    (st : SpecPipeline S) (p : Proposal) :
    ((st.onNotarize exec p).onFinalize exec p).committed = exec st.committed p := by
  simp [SpecPipeline.onNotarize, SpecPipeline.onFinalize]

/-- Theorem 3b (Speculative Rollback Safety):
    Speculatively executing on `Notarize(p)` and rolling back on `Nullify` leaves the committed
    state completely unchanged with zero state leak. -/
theorem pipelined_speculative_rollback_safe {S : Type} (exec : S → Proposal → S)
    (st : SpecPipeline S) (p : Proposal) :
    ((st.onNotarize exec p).onNullify).committed = st.committed ∧
    ((st.onNotarize exec p).onNullify).speculative = none := by
  simp [SpecPipeline.onNotarize, SpecPipeline.onNullify]

/-! ### Optimization 4: Aggressive `batcher` Skipping & Historical Pruning -/

/-- View number associated with a `Subject`. -/
def Subject.view : Subject → View
  | .notarize p => p.view
  | .nullify  v => v
  | .finalize p => p.view

/-- Prune all buffered votes whose view is strictly below `minLiveView` (e.g., `finalizedView`). -/
def pruneBefore (minLiveView : View) (msgs : List SignedVote) : List SignedVote :=
  msgs.filter (fun m => decide (minLiveView ≤ m.subject.view))

/-- Theorem 4 (Pruning Transparency):
    Aggressively pruning all buffered votes for views `< minLiveView` preserves the exact
    `validSignersFor` quorum for every live or future subject (`subj.view ≥ minLiveView`). -/
theorem batcher_pruning_preserves_live_quorum
    (vals : List Validator) (verify : SignedVote → Bool)
    (minLiveView : View) (subj : Subject) (msgs : List SignedVote)
    (hLive : minLiveView ≤ subj.view)
    (hQuorum : IsQuorum vals (validSignersFor verify subj msgs)) :
    IsQuorum vals (validSignersFor verify subj (pruneBefore minLiveView msgs)) := by
  unfold IsQuorum at *
  have hSub : ∀ id, (validSignersFor verify subj msgs).contains id = true →
      (validSignersFor verify subj (pruneBefore minLiveView msgs)).contains id = true := by
    intro id hIn
    unfold validSignersFor at hIn ⊢
    rw [contains_eq_true_iff_mem, List.mem_map] at hIn ⊢
    obtain ⟨m, hmFilt, hmSig⟩ := hIn
    rw [List.mem_filter] at hmFilt
    obtain ⟨hmMem, hmCond⟩ := hmFilt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmCond
    obtain ⟨hVer, hSubj⟩ := hmCond
    refine ⟨m, ?_, hmSig⟩
    rw [List.mem_filter]
    refine ⟨?_, by simp [hVer, hSubj]⟩
    unfold pruneBefore
    rw [List.mem_filter]
    exact ⟨hmMem, by rw [hSubj]; simp [hLive]⟩
  have hMono := stakeOf_mono vals hSub
  omega

end LeanSimplex
