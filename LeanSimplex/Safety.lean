import LeanSimplex.Types
import LeanSimplex.Quorum

namespace LeanSimplex

/-- Abstract asynchronous vote & certification history of a Commonware Simplex execution.
    Safety is intentionally decoupled from clocks, timers, and network delivery delays. -/
structure VoteHistory where
  votedNotarize : ValidatorId → Proposal → Prop
  votedNullify  : ValidatorId → View → Prop
  votedFinalize : ValidatorId → Proposal → Prop
  certified     : ValidatorId → Proposal → Prop

/-- A proposal `p` is notarized if a >2/3 stake quorum voted `Notarize(p)`. -/
def IsNotarized (H : VoteHistory) (vals : List Validator) (p : Proposal) : Prop :=
  ∃ signers : List ValidatorId,
    IsQuorum vals signers ∧
    ∀ id, signers.contains id = true → H.votedNotarize id p

/-- A view `h` is nullified if a >2/3 stake quorum voted `Nullify(h)`. -/
def IsNullified (H : VoteHistory) (vals : List Validator) (h : View) : Prop :=
  ∃ signers : List ValidatorId,
    IsQuorum vals signers ∧
    ∀ id, signers.contains id = true → H.votedNullify id h

/-- A proposal `p` is finalized if a >2/3 stake quorum voted `Finalize(p)`. -/
def IsFinalized (H : VoteHistory) (vals : List Validator) (p : Proposal) : Prop :=
  ∃ signers : List ValidatorId,
    IsQuorum vals signers ∧
    ∀ id, signers.contains id = true → H.votedFinalize id p

/-- Honest-validator protocol rules for Commonware Simplex (`Notarize` / `Certify` / `Finalize` / `Nullify`).
    Any honest validator (`byz.contains id = false`) obeys these local invariants. -/
structure HonestRules (H : VoteHistory) (vals : List Validator) (byz : List ValidatorId) : Prop where
  /-- Honest validators cast at most one `Notarize` vote per view. -/
  unique_notarize :
    ∀ id p₁ p₂, byz.contains id = false →
      H.votedNotarize id p₁ → H.votedNotarize id p₂ → p₁.view = p₂.view → p₁ = p₂
  /-- Honest validators cast at most one `Finalize` vote per view. -/
  unique_finalize :
    ∀ id p₁ p₂, byz.contains id = false →
      H.votedFinalize id p₁ → H.votedFinalize id p₂ → p₁.view = p₂.view → p₁ = p₂
  /-- Honest validators never cast both `Nullify(h)` and `Finalize(p)` for the same view `h`. -/
  nullify_finalize_mutex :
    ∀ id p, byz.contains id = false →
      H.votedNullify id p.view → H.votedFinalize id p → False
  /-- Honest validators only vote `Finalize(p)` after observing `Notarization(p)` and `certify(p) = true`. -/
  finalize_requires_notarized_and_certified :
    ∀ id p, byz.contains id = false →
      H.votedFinalize id p → IsNotarized H vals p ∧ H.certified id p
  /-- Honest validators only vote `Notarize(p)` if `p.parentView < p.view`, every skipped intermediate
      view `k` (`p.parentView < k < p.view`) is nullified, and (when `p.parentView > 0`) a notarized
      parent proposal exists at `p.parentView` with matching digest. -/
  notarize_valid_parent :
    ∀ id p, byz.contains id = false → H.votedNotarize id p →
      p.parentView < p.view ∧
      (∀ k, p.parentView < k → k < p.view → IsNullified H vals k) ∧
      (p.parentView > 0 → ∃ parent,
        IsNotarized H vals parent ∧ parent.view = p.parentView ∧ parent.digest = p.parentDigest)

/-! ### Local (Single-View) Safety Lemmas -/

/-- Lemma 1a: If `p` is finalized at view `p.view`, no `Nullification` can form at `p.view`. -/
theorem finalized_implies_no_nullification
    {H : VoteHistory} {vals : List Validator} {byz : List ValidatorId}
    (hByz : ByzantineBound vals byz)
    (hRules : HonestRules H vals byz)
    {p : Proposal} (hFin : IsFinalized H vals p) (hNull : IsNullified H vals p.view) :
    False := by
  obtain ⟨sFin, hqFin, hVotesFin⟩ := hFin
  obtain ⟨sNull, hqNull, hVotesNull⟩ := hNull
  obtain ⟨v, _, hvFin, hvNull, hvHonest⟩ :=
    quorum_intersection_honest vals byz sFin sNull hByz hqFin hqNull
  exact hRules.nullify_finalize_mutex v.id p hvHonest (hVotesNull v.id hvNull) (hVotesFin v.id hvFin)

/-- Lemma 1b: At most one proposal can be notarized in any given view. -/
theorem notarization_unique_per_view
    {H : VoteHistory} {vals : List Validator} {byz : List ValidatorId}
    (hByz : ByzantineBound vals byz)
    (hRules : HonestRules H vals byz)
    {p₁ p₂ : Proposal}
    (hNot₁ : IsNotarized H vals p₁) (hNot₂ : IsNotarized H vals p₂)
    (hView : p₁.view = p₂.view) :
    p₁ = p₂ := by
  obtain ⟨s₁, hq₁, hv₁⟩ := hNot₁
  obtain ⟨s₂, hq₂, hv₂⟩ := hNot₂
  obtain ⟨v, _, hIn₁, hIn₂, hHonest⟩ :=
    quorum_intersection_honest vals byz s₁ s₂ hByz hq₁ hq₂
  exact hRules.unique_notarize v.id p₁ p₂ hHonest (hv₁ v.id hIn₁) (hv₂ v.id hIn₂) hView

/-- Lemma 1c: At most one proposal can be finalized in any given view. -/
theorem finalization_unique_per_view
    {H : VoteHistory} {vals : List Validator} {byz : List ValidatorId}
    (hByz : ByzantineBound vals byz)
    (hRules : HonestRules H vals byz)
    {p₁ p₂ : Proposal}
    (hFin₁ : IsFinalized H vals p₁) (hFin₂ : IsFinalized H vals p₂)
    (hView : p₁.view = p₂.view) :
    p₁ = p₂ := by
  obtain ⟨s₁, hq₁, hv₁⟩ := hFin₁
  obtain ⟨s₂, hq₂, hv₂⟩ := hFin₂
  obtain ⟨v, _, hIn₁, hIn₂, hHonest⟩ :=
    quorum_intersection_honest vals byz s₁ s₂ hByz hq₁ hq₂
  exact hRules.unique_finalize v.id p₁ p₂ hHonest (hv₁ v.id hIn₁) (hv₂ v.id hIn₂) hView

/-- Every finalized proposal is also notarized (and certified by at least one honest validator). -/
theorem finalized_implies_notarized
    {H : VoteHistory} {vals : List Validator} {byz : List ValidatorId}
    (hByz : ByzantineBound vals byz)
    (hRules : HonestRules H vals byz)
    {p : Proposal} (hFin : IsFinalized H vals p) :
    IsNotarized H vals p := by
  obtain ⟨sFin, hqFin, hVotesFin⟩ := hFin
  obtain ⟨v, _, hvIn, hvHonest⟩ := quorum_has_honest vals byz sFin hByz hqFin
  exact (hRules.finalize_requires_notarized_and_certified v.id p hvHonest (hVotesFin v.id hvIn)).1

/-! ### Global Chain Consistency (Inductive Safety Across Views) -/

/-- `Extends H vals p q` holds when `q` is reachable from `p` by following notarized parent links. -/
inductive Extends (H : VoteHistory) (vals : List Validator) : Proposal → Proposal → Prop where
  | refl (p : Proposal) : Extends H vals p p
  | step {p mid q : Proposal}
      (hExt : Extends H vals p mid)
      (hNotMid : IsNotarized H vals mid)
      (hParentView : q.parentView = mid.view)
      (hParentDigest : q.parentDigest = mid.digest) :
      Extends H vals p q

/-- Lemma 2 (Global Safety / Chain Consistency):
    If proposal `p` is finalized at a non-genesis view `p.view > 0`, then EVERY notarized
    proposal `q` at any view `q.view ≥ p.view` extends `p`. -/
theorem chain_consistency
    {H : VoteHistory} {vals : List Validator} {byz : List ValidatorId}
    (hByz : ByzantineBound vals byz)
    (hRules : HonestRules H vals byz)
    {p : Proposal} (hPos : p.view > 0) (hFin : IsFinalized H vals p) :
    ∀ q, IsNotarized H vals q → p.view ≤ q.view → Extends H vals p q := by
  intro q
  -- Strong induction on `q.view`
  suffices hInd : ∀ n, ∀ q : Proposal, q.view = n →
      IsNotarized H vals q → p.view ≤ q.view → Extends H vals p q by
    exact hInd q.view q rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q hqView hNotQ hLe
    by_cases hEq : q.view = p.view
    · -- Base case: same view as finalized `p`
      have hNotP := finalized_implies_notarized hByz hRules hFin
      have hqp : q = p := notarization_unique_per_view hByz hRules hNotQ hNotP hEq
      subst hqp
      exact Extends.refl q
    · -- Inductive step: `p.view < q.view`
      have hLt : p.view < q.view := Nat.lt_of_le_of_ne hLe (Ne.symm hEq)
      obtain ⟨sQ, hqQ, hVotesQ⟩ := hNotQ
      obtain ⟨v, _, hvIn, hvHonest⟩ := quorum_has_honest vals byz sQ hByz hqQ
      obtain ⟨hParLt, hSkippedNull, hParExists⟩ :=
        hRules.notarize_valid_parent v.id q hvHonest (hVotesQ v.id hvIn)
      -- `q` cannot skip over `p.view`, otherwise `p.view` would be nullified
      have hParGe : p.view ≤ q.parentView := by
        apply Nat.le_of_not_lt
        intro hParLtP
        have hNullP : IsNullified H vals p.view := hSkippedNull p.view hParLtP hLt
        exact finalized_implies_no_nullification hByz hRules hFin hNullP
      have hParPos : q.parentView > 0 := Nat.lt_of_lt_of_le hPos hParGe
      obtain ⟨parent, hNotPar, hParView, hParDigest⟩ := hParExists hParPos
      have hParLtN : parent.view < n := by
        rw [hParView, ← hqView]
        exact hParLt
      have hExtPar : Extends H vals p parent :=
        ih parent.view hParLtN parent rfl hNotPar (by rw [hParView]; exact hParGe)
      exact Extends.step hExtPar hNotPar hParView.symm hParDigest.symm

/-- Corollary: Any two finalized proposals are comparable—the higher-view one extends the lower. -/
theorem finalized_chain_comparable
    {H : VoteHistory} {vals : List Validator} {byz : List ValidatorId}
    (hByz : ByzantineBound vals byz)
    (hRules : HonestRules H vals byz)
    {p₁ p₂ : Proposal}
    (hPos₁ : p₁.view > 0) (hPos₂ : p₂.view > 0)
    (hFin₁ : IsFinalized H vals p₁) (hFin₂ : IsFinalized H vals p₂) :
    Extends H vals p₁ p₂ ∨ Extends H vals p₂ p₁ := by
  by_cases hLe : p₁.view ≤ p₂.view
  · left
    exact chain_consistency hByz hRules hPos₁ hFin₁ p₂ (finalized_implies_notarized hByz hRules hFin₂) hLe
  · right
    have hLe₂ : p₂.view ≤ p₁.view := Nat.le_of_lt (Nat.lt_of_not_le hLe)
    exact chain_consistency hByz hRules hPos₂ hFin₂ p₁ (finalized_implies_notarized hByz hRules hFin₁) hLe₂

/-! ### Accountable Safety (Constructive Slashing Evidence Extraction) -/

/-- Constructive slashing extractor for `NullifyFinalize`:
    Even if `ByzantineBound` is violated, any pair of `Finalization(p)` and `Nullification(p.view)`
    yields a concrete list of equivocators holding strictly more than 1/3 of total stake,
    together with valid `ConflictEvidence.nullifyFinalize` for every validator in the list. -/
theorem accountable_safety_nullify_finalize
    {H : VoteHistory} {vals : List Validator} {p : Proposal}
    {sFin sNull : List ValidatorId}
    (hqFin : IsQuorum vals sFin) (hVotesFin : ∀ id, sFin.contains id = true → H.votedFinalize id p)
    (hqNull : IsQuorum vals sNull) (hVotesNull : ∀ id, sNull.contains id = true → H.votedNullify id p.view) :
    let culprits := interIds sFin sNull
    3 * stakeOf vals culprits > totalStake vals ∧
    ∀ id, culprits.contains id = true →
      H.votedFinalize id p ∧ H.votedNullify id p.view ∧
      ∃ ev : ConflictEvidence, ev = ConflictEvidence.nullifyFinalize id p.view p := by
  intro culprits
  refine ⟨accountable_quorum_overlap vals sFin sNull hqFin hqNull, ?_⟩
  intro id hIn
  rw [contains_interIds, Bool.and_eq_true] at hIn
  exact ⟨hVotesFin id hIn.1, hVotesNull id hIn.2, ConflictEvidence.nullifyFinalize id p.view p, rfl⟩

/-- Constructive slashing extractor for `ConflictingNotarize`:
    Two distinct notarizations in the same view constructively yield >1/3 stake of equivocators. -/
theorem accountable_safety_conflicting_notarize
    {H : VoteHistory} {vals : List Validator} {p₁ p₂ : Proposal}
    (_hView : p₁.view = p₂.view) (_hNe : p₁ ≠ p₂)
    {s₁ s₂ : List ValidatorId}
    (hq₁ : IsQuorum vals s₁) (hv₁ : ∀ id, s₁.contains id = true → H.votedNotarize id p₁)
    (hq₂ : IsQuorum vals s₂) (hv₂ : ∀ id, s₂.contains id = true → H.votedNotarize id p₂) :
    let culprits := interIds s₁ s₂
    3 * stakeOf vals culprits > totalStake vals ∧
    ∀ id, culprits.contains id = true →
      H.votedNotarize id p₁ ∧ H.votedNotarize id p₂ ∧
      ∃ ev : ConflictEvidence, ev = ConflictEvidence.conflictingNotarize id p₁.view p₁ p₂ := by
  intro culprits
  refine ⟨accountable_quorum_overlap vals s₁ s₂ hq₁ hq₂, ?_⟩
  intro id hIn
  rw [contains_interIds, Bool.and_eq_true] at hIn
  exact ⟨hv₁ id hIn.1, hv₂ id hIn.2, ConflictEvidence.conflictingNotarize id p₁.view p₁ p₂, rfl⟩

end LeanSimplex
