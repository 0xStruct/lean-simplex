import LeanSimplex.Types
import LeanSimplex.Quorum
import LeanSimplex.Safety
import LeanSimplex.WalRecovery

namespace LeanSimplex

/-! ### End-to-End Refinement: Crash-Safe Replicas → Global Chain Consistency

This module bridges the executable per-replica WAL + stateful-XMSS state machine
(`WalRecovery.lean`) to the global asynchronous safety proof (`Safety.lean`).

Specifically, given a network where every honest validator `v` runs `ReplicaState.step`
(with arbitrary crashes & recoveries) and respects the certificate/parent guards before
invoking `doNotarize` / `doFinalize`, the induced global `VoteHistory` satisfies
`HonestRules`, and therefore `chain_consistency` and `finalized_chain_comparable` hold
for the executable crash-prone system. -/

/-- Network configuration with a validator set, a Byzantine subset, and per-validator event
    traces that may contain ordinary or minimal-WAL recoveries. -/
structure NetworkRun where
  vals   : List Validator
  byz    : List ValidatorId
  traces : ValidatorId → List ReplicaEvent

/-- Final replica state of validator `id` after executing its trace. -/
def NetworkRun.stateOf (run : NetworkRun) (id : ValidatorId) : ReplicaState :=
  (ReplicaState.init id).runTrace (run.traces id)

/-- Global `VoteHistory` induced by all votes emitted by honest replicas (and arbitrary
    adversarial votes from Byzantine validators). -/
structure InducedHistory (run : NetworkRun) where
  history : VoteHistory
  /-- For honest validators, `votedNotarize` holds iff the replica actually emitted `Notarize`. -/
  honest_notarize :
    ∀ id p, run.byz.contains id = false →
      (history.votedNotarize id p ↔
        ∃ s, ({ signer := id, subject := .notarize p, slot := s } : SignedVote) ∈
          (run.stateOf id).emitted)
  /-- For honest validators, `votedNullify` holds iff the replica actually emitted `Nullify`. -/
  honest_nullify :
    ∀ id h, run.byz.contains id = false →
      (history.votedNullify id h ↔
        ∃ s, ({ signer := id, subject := .nullify h, slot := s } : SignedVote) ∈
          (run.stateOf id).emitted)
  /-- For honest validators, `votedFinalize` holds iff the replica actually emitted `Finalize`. -/
  honest_finalize :
    ∀ id p, run.byz.contains id = false →
      (history.votedFinalize id p ↔
        ∃ s, ({ signer := id, subject := .finalize p, slot := s } : SignedVote) ∈
          (run.stateOf id).emitted)
  /-- For honest validators, `certified` reflects a successful certification in the trace,
      even if minimal-WAL recovery discarded its volatile record. -/
  honest_certified :
    ∀ id p, run.byz.contains id = false →
      (history.certified id p ↔ p ∈ (run.stateOf id).certifiedHistory)

/-- External certificate guards checked by the `voter` actor before triggering
    `doNotarize` / `doFinalize` on the local replica state machine. -/
structure NetworkGuards (run : NetworkRun) (ih : InducedHistory run) : Prop where
  /-- Before emitting `Finalize(p)`, an honest replica observed a `Notarization(p)`. -/
  finalize_guarded_by_notarization :
    ∀ id p s, run.byz.contains id = false →
      ({ signer := id, subject := .finalize p, slot := s } : SignedVote) ∈ (run.stateOf id).emitted →
      IsNotarized ih.history run.vals p
  /-- Before emitting `Notarize(p)`, an honest replica verified `p.parentView < p.view`,
      nullification certificates for all skipped intermediate views, and a notarized parent. -/
  notarize_guarded_by_parent :
    ∀ id p s, run.byz.contains id = false →
      ({ signer := id, subject := .notarize p, slot := s } : SignedVote) ∈ (run.stateOf id).emitted →
      p.parentView < p.view ∧
      (∀ k, p.parentView < k → k < p.view → IsNullified ih.history run.vals k) ∧
      (p.parentView > 0 → ∃ parent,
        IsNotarized ih.history run.vals parent ∧
        parent.view = p.parentView ∧ parent.digest = p.parentDigest)

/-- Refinement Theorem: Any network of crash-prone `ReplicaState`s obeying `NetworkGuards`
    satisfies `HonestRules` on its induced global `VoteHistory`. -/
theorem refinement_honest_rules
    (run : NetworkRun) (ih : InducedHistory run) (hGuards : NetworkGuards run ih) :
    HonestRules ih.history run.vals run.byz where
  unique_notarize := by
    intro id p₁ p₂ hHon h₁ h₂ hView
    obtain ⟨s₁, hEm₁⟩ := (ih.honest_notarize id p₁ hHon).mp h₁
    obtain ⟨s₂, hEm₂⟩ := (ih.honest_notarize id p₂ hHon).mp h₂
    exact crash_safe_unique_notarize id (run.traces id) p₁ p₂ s₁ s₂ hEm₁ hEm₂ hView
  unique_finalize := by
    intro id p₁ p₂ hHon h₁ h₂ hView
    obtain ⟨s₁, hEm₁⟩ := (ih.honest_finalize id p₁ hHon).mp h₁
    obtain ⟨s₂, hEm₂⟩ := (ih.honest_finalize id p₂ hHon).mp h₂
    have hInv := (ReplicaInv.init id).runTrace (run.traces id)
    obtain ⟨_, r₁, hr₁, hSub₁, _⟩ := hInv.emitted_in_wal _ hEm₁
    obtain ⟨_, r₂, hr₂, hSub₂, _⟩ := hInv.emitted_in_wal _ hEm₂
    cases r₁ <;> simp [WalRecord.subject?] at hSub₁
    cases r₂ <;> simp [WalRecord.subject?] at hSub₂
    subst hSub₁; subst hSub₂
    exact hInv.wal_unique_finalize _ _ _ _ hr₁ hr₂ hView
  nullify_finalize_mutex := by
    intro id p hHon hNull hFin
    obtain ⟨sNull, hEmNull⟩ := (ih.honest_nullify id p.view hHon).mp hNull
    obtain ⟨sFin, hEmFin⟩ := (ih.honest_finalize id p hHon).mp hFin
    exact crash_safe_no_nullify_finalize id (run.traces id) p sFin sNull hEmFin hEmNull
  finalize_requires_notarized_and_certified := by
    intro id p hHon hFin
    obtain ⟨sFin, hEmFin⟩ := (ih.honest_finalize id p hHon).mp hFin
    refine ⟨hGuards.finalize_guarded_by_notarization id p sFin hHon hEmFin, ?_⟩
    rw [ih.honest_certified id p hHon]
    have hInv := (ReplicaInv.init id).runTrace (run.traces id)
    obtain ⟨_, r, hr, hSub, _⟩ := hInv.emitted_in_wal _ hEmFin
    cases r <;> simp [WalRecord.subject?] at hSub
    subst hSub
    exact hInv.wal_finalize_certified _ _ hr
  notarize_valid_parent := by
    intro id p hHon hNot
    obtain ⟨s, hEm⟩ := (ih.honest_notarize id p hHon).mp hNot
    exact hGuards.notarize_guarded_by_parent id p s hHon hEm

/-- End-to-End Safety Theorem: Under `ByzantineBound` and `NetworkGuards`, a network of
    crash-prone executable `ReplicaState`s achieves global `chain_consistency` AND
    stateful-XMSS slot uniqueness for every honest validator. -/
theorem end_to_end_crash_safe_consistency
    (run : NetworkRun) (ih : InducedHistory run)
    (hByz : ByzantineBound run.vals run.byz)
    (hGuards : NetworkGuards run ih)
    {p : Proposal} (hPos : p.view > 0) (hFin : IsFinalized ih.history run.vals p) :
    (∀ q, IsNotarized ih.history run.vals q → p.view ≤ q.view → Extends ih.history run.vals p q) ∧
    (∀ id v₁ v₂,
      v₁ ∈ (run.stateOf id).emitted → v₂ ∈ (run.stateOf id).emitted →
      v₁.slot = v₂.slot → v₁ = v₂) := by
  have hRules := refinement_honest_rules run ih hGuards
  refine ⟨chain_consistency hByz hRules hPos hFin, ?_⟩
  intro id v₁ v₂ h₁ h₂ hSlot
  exact crash_safe_xmss_slot_unique id (run.traces id) v₁ v₂ h₁ h₂ hSlot

end LeanSimplex
