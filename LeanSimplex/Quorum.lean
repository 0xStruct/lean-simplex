import LeanSimplex.Types

namespace LeanSimplex

/-- Total stake of a validator set. -/
def totalStake : List Validator → Nat
  | [] => 0
  | v :: vs => v.stake + totalStake vs

/-- Total stake held by validators whose ID appears in `ids`. -/
def stakeOf : List Validator → List ValidatorId → Nat
  | [], _ => 0
  | v :: vs, ids => (if ids.contains v.id then v.stake else 0) + stakeOf vs ids

/-- Set intersection of two validator-ID lists. -/
def interIds (s₁ s₂ : List ValidatorId) : List ValidatorId :=
  s₁.filter (fun id => s₂.contains id)

/-- A signer set forms a BFT quorum iff it holds strictly more than 2/3 of total stake. -/
def IsQuorum (vals : List Validator) (signers : List ValidatorId) : Prop :=
  3 * stakeOf vals signers > 2 * totalStake vals

/-- Standard BFT assumption: Byzantine stake is at most 1/3 of total stake (`≤ T/3`). -/
def ByzantineBound (vals : List Validator) (byz : List ValidatorId) : Prop :=
  3 * stakeOf vals byz ≤ totalStake vals

/-- Version-agnostic equivalence between `List.contains` and `List.Mem` on `ValidatorId`. -/
theorem contains_eq_true_iff_mem (l : List ValidatorId) (x : ValidatorId) :
    l.contains x = true ↔ x ∈ l := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

/-- Helper: membership in `interIds` equals membership in both lists. -/
theorem contains_interIds (s₁ s₂ : List ValidatorId) (x : ValidatorId) :
    (interIds s₁ s₂).contains x = (s₁.contains x && s₂.contains x) := by
  simp [interIds]

/-- Inclusion-exclusion lower bound on stake of overlapping signer sets. -/
theorem stakeOf_inter_ge (vals : List Validator) (s₁ s₂ : List ValidatorId) :
    stakeOf vals (interIds s₁ s₂) + totalStake vals ≥ stakeOf vals s₁ + stakeOf vals s₂ := by
  induction vals with
  | nil =>
    simp [stakeOf, totalStake]
  | cons v vs ih =>
    simp only [stakeOf, totalStake, contains_interIds]
    cases h₁ : s₁.contains v.id <;> cases h₂ : s₂.contains v.id <;> simp <;> omega

/-- Accountable overlap: any two >2/3 quorums intersect in strictly more than 1/3 of total stake. -/
theorem accountable_quorum_overlap
    (vals : List Validator) (s₁ s₂ : List ValidatorId)
    (hq₁ : IsQuorum vals s₁) (hq₂ : IsQuorum vals s₂) :
    3 * stakeOf vals (interIds s₁ s₂) > totalStake vals := by
  have hge := stakeOf_inter_ge vals s₁ s₂
  unfold IsQuorum at hq₁ hq₂
  omega

/-- If `s` has strictly more stake than `byz`, then `s` contains at least one non-Byzantine validator. -/
theorem exists_honest_of_stake_gt
    (vals : List Validator) (s byz : List ValidatorId)
    (h : stakeOf vals s > stakeOf vals byz) :
    ∃ v ∈ vals, s.contains v.id = true ∧ byz.contains v.id = false := by
  induction vals with
  | nil =>
    simp [stakeOf] at h
  | cons v vs ih =>
    simp only [stakeOf] at h
    cases hs : s.contains v.id with
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      have h' : stakeOf vs s > stakeOf vs byz := by
        cases hb : byz.contains v.id <;> simp at h <;> omega
      obtain ⟨u, huMem, huS, huB⟩ := ih h'
      exact ⟨u, List.Mem.tail v huMem, huS, huB⟩
    | true =>
      cases hb : byz.contains v.id with
      | false =>
        exact ⟨v, List.Mem.head vs, hs, hb⟩
      | true =>
        simp only [hs, hb, ↓reduceIte] at h
        have h' : stakeOf vs s > stakeOf vs byz := by omega
        obtain ⟨u, huMem, huS, huB⟩ := ih h'
        exact ⟨u, List.Mem.tail v huMem, huS, huB⟩

/-- Quorum intersection: under `ByzantineBound`, any two quorums share at least one honest validator. -/
theorem quorum_intersection_honest
    (vals : List Validator) (byz s₁ s₂ : List ValidatorId)
    (hByz : ByzantineBound vals byz)
    (hq₁ : IsQuorum vals s₁) (hq₂ : IsQuorum vals s₂) :
    ∃ v ∈ vals, s₁.contains v.id = true ∧ s₂.contains v.id = true ∧ byz.contains v.id = false := by
  have hoverlap := accountable_quorum_overlap vals s₁ s₂ hq₁ hq₂
  unfold ByzantineBound at hByz
  have hgt : stakeOf vals (interIds s₁ s₂) > stakeOf vals byz := by omega
  obtain ⟨v, hvMem, hvInter, hvHonest⟩ := exists_honest_of_stake_gt vals (interIds s₁ s₂) byz hgt
  rw [contains_interIds, Bool.and_eq_true] at hvInter
  exact ⟨v, hvMem, hvInter.1, hvInter.2, hvHonest⟩

/-- Every single quorum contains at least one honest validator under `ByzantineBound`. -/
theorem quorum_has_honest
    (vals : List Validator) (byz s : List ValidatorId)
    (hByz : ByzantineBound vals byz)
    (hq : IsQuorum vals s) :
    ∃ v ∈ vals, s.contains v.id = true ∧ byz.contains v.id = false := by
  unfold IsQuorum at hq
  unfold ByzantineBound at hByz
  have hgt : stakeOf vals s > stakeOf vals byz := by omega
  exact exists_honest_of_stake_gt vals s byz hgt

end LeanSimplex
