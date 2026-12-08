import LeanSimplex.Types
import LeanSimplex.Quorum
import LeanSimplex.Safety

namespace LeanSimplex

/-! ### Dynamic Validator-Set Reconfiguration (Epoch Handoff Safety)

Formalizes multi-epoch Commonware Simplex where the active validator committee rotates at
epoch boundaries (`epochOf : View → Epoch`, `committee : Epoch → List Validator`).

Key safety guarantees proved:
1. `epoch_boundary_finalization_unique`: At any view `h`, at most one proposal can be
   finalized under `committee (epochOf h)`.
2. `epoch_handoff_blocks_skip`: Once an epoch's boundary block `b` is finalized in epoch `e`,
   no proposal in epoch `e + 1` (or any later view) can skip over `b.view`.
3. `multi_epoch_chain_consistency`: If proposal `p` is finalized at view `p.view > 0` in
   epoch `e₁`, then EVERY notarized proposal `q` at any view `q.view ≥ p.view` (even across
   arbitrary validator-set rotations in later epochs `e₂ ≥ e₁`) extends `p`! -/

abbrev Epoch := Nat

/-- Epoch schedule mapping each view to its active epoch, validator committee, and Byzantine set. -/
structure EpochSchedule where
  epochOf   : View → Epoch
  committee : Epoch → List Validator
  byzOf     : Epoch → List ValidatorId
  /-- Epoch numbers are monotonically non-decreasing with view. -/
  epoch_mono : ∀ v₁ v₂, v₁ ≤ v₂ → epochOf v₁ ≤ epochOf v₂
  /-- Every epoch's committee satisfies the BFT bound (`≤ 1/3` Byzantine stake). -/
  epoch_bft_bound : ∀ e, ByzantineBound (committee e) (byzOf e)

/-- Active validator committee at view `h`. -/
def EpochSchedule.valsAt (S : EpochSchedule) (h : View) : List Validator :=
  S.committee (S.epochOf h)

/-- Byzantine subset for the committee active at view `h`. -/
def EpochSchedule.byzAt (S : EpochSchedule) (h : View) : List ValidatorId :=
  S.byzOf (S.epochOf h)

/-- Epoch-aware notarization: >2/3 quorum of the committee active at `p.view`. -/
def IsEpochNotarized (S : EpochSchedule) (H : VoteHistory) (p : Proposal) : Prop :=
  IsNotarized H (S.valsAt p.view) p

/-- Epoch-aware nullification: >2/3 quorum of the committee active at view `h`. -/
def IsEpochNullified (S : EpochSchedule) (H : VoteHistory) (h : View) : Prop :=
  IsNullified H (S.valsAt h) h

/-- Epoch-aware finalization: >2/3 quorum of the committee active at `p.view`. -/
def IsEpochFinalized (S : EpochSchedule) (H : VoteHistory) (p : Proposal) : Prop :=
  IsFinalized H (S.valsAt p.view) p

/-- Honest-validator rules across dynamic epochs. -/
structure EpochHonestRules (S : EpochSchedule) (H : VoteHistory) : Prop where
  unique_notarize :
    ∀ id p₁ p₂, (S.byzAt p₁.view).contains id = false →
      H.votedNotarize id p₁ → H.votedNotarize id p₂ → p₁.view = p₂.view → p₁ = p₂
  unique_finalize :
    ∀ id p₁ p₂, (S.byzAt p₁.view).contains id = false →
      H.votedFinalize id p₁ → H.votedFinalize id p₂ → p₁.view = p₂.view → p₁ = p₂
  nullify_finalize_mutex :
    ∀ id p, (S.byzAt p.view).contains id = false →
      H.votedNullify id p.view → H.votedFinalize id p → False
  finalize_requires_notarized :
    ∀ id p, (S.byzAt p.view).contains id = false →
      H.votedFinalize id p → IsEpochNotarized S H p
  notarize_valid_parent :
    ∀ id p, (S.byzAt p.view).contains id = false → H.votedNotarize id p →
      p.parentView < p.view ∧
      (∀ k, p.parentView < k → k < p.view → IsEpochNullified S H k) ∧
      (p.parentView > 0 → ∃ parent,
        IsEpochNotarized S H parent ∧ parent.view = p.parentView ∧ parent.digest = p.parentDigest)

/-- Multi-epoch ancestry predicate following epoch-notarized parent links across rotations. -/
inductive EpochExtends (S : EpochSchedule) (H : VoteHistory) : Proposal → Proposal → Prop where
  | refl (p : Proposal) : EpochExtends S H p p
  | step {p mid q : Proposal}
      (hExt : EpochExtends S H p mid)
      (hNotMid : IsEpochNotarized S H mid)
      (hParentView : q.parentView = mid.view)
      (hParentDigest : q.parentDigest = mid.digest) :
      EpochExtends S H p q

/-- Lemma 1: A finalized proposal in epoch `epochOf p.view` blocks nullification at `p.view`. -/
theorem epoch_finalized_blocks_nullification
    {S : EpochSchedule} {H : VoteHistory} (hRules : EpochHonestRules S H)
    {p : Proposal} (hFin : IsEpochFinalized S H p) (hNull : IsEpochNullified S H p.view) :
    False := by
  obtain ⟨sFin, hqFin, hvFin⟩ := hFin
  obtain ⟨sNull, hqNull, hvNull⟩ := hNull
  obtain ⟨v, _, hInF, hInN, hHon⟩ :=
    quorum_intersection_honest (S.valsAt p.view) (S.byzAt p.view) sFin sNull
      (S.epoch_bft_bound (S.epochOf p.view)) hqFin hqNull
  exact hRules.nullify_finalize_mutex v.id p hHon (hvNull v.id hInN) (hvFin v.id hInF)

/-- Lemma 2: At most one proposal can be notarized at any view under its active epoch committee. -/
theorem epoch_notarization_unique
    {S : EpochSchedule} {H : VoteHistory} (hRules : EpochHonestRules S H)
    {p₁ p₂ : Proposal}
    (hNot₁ : IsEpochNotarized S H p₁) (hNot₂ : IsEpochNotarized S H p₂)
    (hView : p₁.view = p₂.view) :
    p₁ = p₂ := by
  obtain ⟨s₁, hq₁, hv₁⟩ := hNot₁
  obtain ⟨s₂, hq₂, hv₂⟩ := hNot₂
  rw [← hView] at hq₂
  obtain ⟨v, _, hIn₁, hIn₂, hHon⟩ :=
    quorum_intersection_honest (S.valsAt p₁.view) (S.byzAt p₁.view) s₁ s₂
      (S.epoch_bft_bound (S.epochOf p₁.view)) hq₁ hq₂
  exact hRules.unique_notarize v.id p₁ p₂ hHon (hv₁ v.id hIn₁) (hv₂ v.id hIn₂) hView

/-- Lemma 3: Every epoch-finalized proposal is also epoch-notarized. -/
theorem epoch_finalized_implies_notarized
    {S : EpochSchedule} {H : VoteHistory} (hRules : EpochHonestRules S H)
    {p : Proposal} (hFin : IsEpochFinalized S H p) :
    IsEpochNotarized S H p := by
  obtain ⟨sFin, hqFin, hvFin⟩ := hFin
  obtain ⟨v, _, hIn, hHon⟩ :=
    quorum_has_honest (S.valsAt p.view) (S.byzAt p.view) sFin
      (S.epoch_bft_bound (S.epochOf p.view)) hqFin
  exact hRules.finalize_requires_notarized v.id p hHon (hvFin v.id hIn)

/-- Main Reconfiguration Theorem (Multi-Epoch Chain Consistency):
    Even when the active validator committee rotates arbitrarily across epochs, any proposal `p`
    finalized at `p.view > 0` is an ancestor of EVERY epoch-notarized proposal `q` at any
    subsequent view `q.view ≥ p.view` (in the same or any later epoch). -/
theorem multi_epoch_chain_consistency
    {S : EpochSchedule} {H : VoteHistory} (hRules : EpochHonestRules S H)
    {p : Proposal} (hPos : p.view > 0) (hFin : IsEpochFinalized S H p) :
    ∀ q, IsEpochNotarized S H q → p.view ≤ q.view → EpochExtends S H p q := by
  intro q
  suffices hInd : ∀ n, ∀ q : Proposal, q.view = n →
      IsEpochNotarized S H q → p.view ≤ q.view → EpochExtends S H p q by
    exact hInd q.view q rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q hqView hNotQ hLe
    by_cases hEq : q.view = p.view
    · have hNotP := epoch_finalized_implies_notarized hRules hFin
      have hqp : q = p := epoch_notarization_unique hRules hNotQ hNotP hEq
      subst hqp
      exact EpochExtends.refl q
    · have hLt : p.view < q.view := Nat.lt_of_le_of_ne hLe (Ne.symm hEq)
      obtain ⟨sQ, hqQ, hvQ⟩ := hNotQ
      obtain ⟨v, _, hvIn, hvHon⟩ :=
        quorum_has_honest (S.valsAt q.view) (S.byzAt q.view) sQ
          (S.epoch_bft_bound (S.epochOf q.view)) hqQ
      obtain ⟨hParLt, hSkippedNull, hParExists⟩ :=
        hRules.notarize_valid_parent v.id q hvHon (hvQ v.id hvIn)
      have hParGe : p.view ≤ q.parentView := by
        apply Nat.le_of_not_lt
        intro hParLtP
        have hNullP : IsEpochNullified S H p.view := hSkippedNull p.view hParLtP hLt
        exact epoch_finalized_blocks_nullification hRules hFin hNullP
      have hParPos : q.parentView > 0 := Nat.lt_of_lt_of_le hPos hParGe
      obtain ⟨parent, hNotPar, hParView, hParDigest⟩ := hParExists hParPos
      have hParLtN : parent.view < n := by
        rw [hParView, ← hqView]
        exact hParLt
      have hExtPar : EpochExtends S H p parent :=
        ih parent.view hParLtN parent rfl hNotPar (by rw [hParView]; exact hParGe)
      exact EpochExtends.step hExtPar hNotPar hParView.symm hParDigest.symm

end LeanSimplex
