import LeanSimplex.Types
import LeanSimplex.Quorum

namespace LeanSimplex

/-! ### Commonware `batcher` Lazy-Verification Transparency & Conflict Detection

Models `commonware_consensus::simplex::actors::batcher`, which collects raw votes from peers,
lazily verifies signatures once enough candidate votes arrive for a subject, and surfaces
`ConflictEvidence` (`ConflictingNotarize`, `NullifyFinalize`) for attributable schemes. -/

/-- Extract signers of cryptographically valid votes matching `subj` from a raw message batch. -/
def validSignersFor (verify : SignedVote → Bool) (subj : Subject) (msgs : List SignedVote) :
    List ValidatorId :=
  (msgs.filter (fun m => verify m && decide (m.subject = subj))).map (fun m => m.signer)

/-- Helper: if `s₁ ⊆ s₂` (as ID membership), then `stakeOf vals s₁ ≤ stakeOf vals s₂`. -/
theorem stakeOf_mono (vals : List Validator) {s₁ s₂ : List ValidatorId}
    (hSub : ∀ id, s₁.contains id = true → s₂.contains id = true) :
    stakeOf vals s₁ ≤ stakeOf vals s₂ := by
  induction vals with
  | nil => simp [stakeOf]
  | cons v vs ih =>
    simp only [stakeOf]
    cases h₁ : s₁.contains v.id with
    | false =>
      have := ih
      cases s₂.contains v.id <;> simp <;> omega
    | true =>
      have h₂ : s₂.contains v.id = true := hSub v.id h₁
      rw [h₂]
      simp only [↓reduceIte]
      exact Nat.add_le_add_left ih v.stake

/-- Helper: `stakeOf` never exceeds `totalStake`. -/
theorem stakeOf_le_totalStake (vals : List Validator) (s : List ValidatorId) :
    stakeOf vals s ≤ totalStake vals := by
  induction vals with
  | nil => simp [stakeOf, totalStake]
  | cons v vs ih =>
    simp only [stakeOf, totalStake]
    cases s.contains v.id <;> simp <;> omega

/-- Helper: a valid vote in `msgs` puts its signer into `validSignersFor`. -/
theorem mem_validSignersFor (verify : SignedVote → Bool) (subj : Subject)
    (msgs : List SignedVote) (m : SignedVote)
    (hMem : m ∈ msgs) (hVer : verify m = true) (hSubj : m.subject = subj) :
    (validSignersFor verify subj msgs).contains m.signer = true := by
  unfold validSignersFor
  rw [contains_eq_true_iff_mem, List.mem_map]
  refine ⟨m, ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨hMem, by simp [hVer, hSubj]⟩

/-- Batcher Transparency (Anti-Pollution):
    Arbitrary Byzantine spam (invalid signatures or votes for other subjects) inside `msgs`
    CANNOT prevent a valid quorum of votes for `subj` from forming a verified certificate. -/
theorem batcher_transparency
    (vals : List Validator) (verify : SignedVote → Bool)
    (subj : Subject) (msgs : List SignedVote) (honestSigners : List ValidatorId)
    (hQuorum : IsQuorum vals honestSigners)
    (hPresent : ∀ id, honestSigners.contains id = true →
      ∃ m ∈ msgs, m.signer = id ∧ verify m = true ∧ m.subject = subj) :
    IsQuorum vals (validSignersFor verify subj msgs) := by
  unfold IsQuorum at *
  have hSub : ∀ id, honestSigners.contains id = true →
      (validSignersFor verify subj msgs).contains id = true := by
    intro id hIn
    obtain ⟨m, hMem, hSig, hVer, hSubj⟩ := hPresent id hIn
    rw [← hSig]
    exact mem_validSignersFor verify subj msgs m hMem hVer hSubj
  have hMono := stakeOf_mono vals hSub
  omega

/-- Detect `NullifyFinalize` equivocation evidence from a batch of raw votes. -/
def detectNullifyFinalize (verify : SignedVote → Bool) (msgs : List SignedVote) :
    List ConflictEvidence :=
  msgs.flatMap fun m₁ =>
    if verify m₁ then
      match m₁.subject with
      | .finalize p =>
        msgs.filterMap fun m₂ =>
          if verify m₂ && decide (m₂.signer = m₁.signer) && decide (m₂.subject = .nullify p.view) then
            some (ConflictEvidence.nullifyFinalize m₁.signer p.view p)
          else
            none
      | _ => []
    else
      []

/-- Completeness of `detectNullifyFinalize`: any valid `Finalize(p)` + `Nullify(p.view)` pair
    from the same signer in `msgs` is guaranteed to emit `ConflictEvidence.nullifyFinalize`. -/
theorem batcher_detects_nullify_finalize
    (verify : SignedVote → Bool) (msgs : List SignedVote)
    (m₁ m₂ : SignedVote) (p : Proposal)
    (hMem₁ : m₁ ∈ msgs) (hMem₂ : m₂ ∈ msgs)
    (hVer₁ : verify m₁ = true) (hVer₂ : verify m₂ = true)
    (hSigner : m₂.signer = m₁.signer)
    (hSubj₁ : m₁.subject = .finalize p)
    (hSubj₂ : m₂.subject = .nullify p.view) :
    ConflictEvidence.nullifyFinalize m₁.signer p.view p ∈ detectNullifyFinalize verify msgs := by
  unfold detectNullifyFinalize
  rw [List.mem_flatMap]
  refine ⟨m₁, hMem₁, ?_⟩
  simp only [hVer₁, ↓reduceIte, hSubj₁]
  rw [List.mem_filterMap]
  refine ⟨m₂, hMem₂, ?_⟩
  simp [hVer₂, hSigner, hSubj₂]

/-- Detect `ConflictingNotarize` equivocation evidence from a batch of raw votes. -/
def detectConflictingNotarize (verify : SignedVote → Bool) (msgs : List SignedVote) :
    List ConflictEvidence :=
  msgs.flatMap fun m₁ =>
    if verify m₁ then
      match m₁.subject with
      | .notarize p₁ =>
        msgs.filterMap fun m₂ =>
          if verify m₂ && decide (m₂.signer = m₁.signer) then
            match m₂.subject with
            | .notarize p₂ =>
              if decide (p₁.view = p₂.view) && decide (p₁ ≠ p₂) then
                some (ConflictEvidence.conflictingNotarize m₁.signer p₁.view p₁ p₂)
              else
                none
            | _ => none
          else
            none
      | _ => []
    else
      []

/-- Completeness of `detectConflictingNotarize`: any two valid conflicting `Notarize` votes
    in the same view from the same signer emit `ConflictEvidence.conflictingNotarize`. -/
theorem batcher_detects_conflicting_notarize
    (verify : SignedVote → Bool) (msgs : List SignedVote)
    (m₁ m₂ : SignedVote) (p₁ p₂ : Proposal)
    (hMem₁ : m₁ ∈ msgs) (hMem₂ : m₂ ∈ msgs)
    (hVer₁ : verify m₁ = true) (hVer₂ : verify m₂ = true)
    (hSigner : m₂.signer = m₁.signer)
    (hSubj₁ : m₁.subject = .notarize p₁)
    (hSubj₂ : m₂.subject = .notarize p₂)
    (hView : p₁.view = p₂.view) (hNe : p₁ ≠ p₂) :
    ConflictEvidence.conflictingNotarize m₁.signer p₁.view p₁ p₂ ∈
      detectConflictingNotarize verify msgs := by
  unfold detectConflictingNotarize
  rw [List.mem_flatMap]
  refine ⟨m₁, hMem₁, ?_⟩
  simp only [hVer₁, ↓reduceIte, hSubj₁]
  rw [List.mem_filterMap]
  refine ⟨m₂, hMem₂, ?_⟩
  simp [hVer₂, hSigner, hSubj₂, hView, hNe]

/-! ### `Elector` Leader Rotation & Honest-Leader Window Guarantee -/

/-- Abstract leader elector assigning each view a designated proposer. -/
abbrev Elector := View → ValidatorId

/-- Helper: non-empty list has positive length. -/
private theorem length_pos_of_ne_empty {α : Type} {l : List α} (h : l ≠ []) : l.length > 0 := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => exact Nat.succ_pos _

/-- Deterministic round-robin elector over a non-empty validator list. -/
def roundRobinElector (vals : List Validator) (hNe : vals ≠ []) (v : View) : ValidatorId :=
  have hLen : vals.length > 0 := length_pos_of_ne_empty hNe
  (vals[v % vals.length]'(Nat.mod_lt v hLen)).id

/-- Helper: every validator in `vals` is elected at some view within `[start, start + vals.length)`. -/
theorem roundRobin_hits_every_index (vals : List Validator) (hNe : vals ≠ [])
    (start : View) (idx : Nat) (hIdx : idx < vals.length) :
    ∃ v, start ≤ v ∧ v < start + vals.length ∧
      roundRobinElector vals hNe v = (vals[idx]'hIdx).id := by
  have hLen : vals.length > 0 := length_pos_of_ne_empty hNe
  have hRemLt : (start : Nat) % vals.length < vals.length := Nat.mod_lt start hLen
  let rem : Nat := (start : Nat) % vals.length
  let offset : Nat := if rem ≤ idx then idx - rem else vals.length + idx - rem
  have hOffLt : offset < vals.length := by
    dsimp only [offset]
    split <;> omega
  refine ⟨start + offset, Nat.le_add_right start offset, Nat.add_lt_add_left hOffLt start, ?_⟩
  unfold roundRobinElector
  have hMod : ((start : Nat) + offset) % vals.length = idx := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hOffLt]
    dsimp only [offset]
    split
    · rename_i hLe
      have hSum : rem + (idx - rem) = idx := Nat.add_sub_of_le hLe
      change (rem + (idx - rem)) % vals.length = idx
      rw [hSum, Nat.mod_eq_of_lt hIdx]
    · rename_i hGt
      have hRemLe : rem ≤ vals.length + idx :=
        Nat.le_trans (Nat.le_of_lt hRemLt) (Nat.le_add_right vals.length idx)
      have hSum : rem + (vals.length + idx - rem) = vals.length + idx :=
        Nat.add_sub_of_le hRemLe
      change (rem + (vals.length + idx - rem)) % vals.length = idx
      rw [hSum, Nat.add_mod_left, Nat.mod_eq_of_lt hIdx]
  simp [hMod]

/-- Honest-Leader Window Theorem:
    Under `ByzantineBound` (with positive total stake), `roundRobinElector` is guaranteed
    to elect an honest leader within any consecutive window of `vals.length` views. -/
theorem roundRobin_elects_honest_in_window
    (vals : List Validator) (hNe : vals ≠ []) (byz : List ValidatorId)
    (hTotalPos : totalStake vals > 0) (hByz : ByzantineBound vals byz) (start : View) :
    ∃ v, start ≤ v ∧ v < start + vals.length ∧
      byz.contains (roundRobinElector vals hNe v) = false := by
  -- Since `3 * stakeOf vals byz ≤ totalStake vals` and `totalStake vals > 0`,
  -- the full validator set has strictly more stake than `byz`.
  have hAllQuorum : IsQuorum vals (vals.map (fun x => x.id)) := by
    unfold IsQuorum
    have hEq : stakeOf vals (vals.map (fun x => x.id)) = totalStake vals := by
      clear hNe hTotalPos hByz
      induction vals with
      | nil => simp [stakeOf, totalStake]
      | cons u us ih =>
        have hSub : ∀ id, (us.map (fun x => x.id)).contains id = true →
            (u.id :: us.map (fun x => x.id)).contains id = true := by
          intro id hIn
          rw [contains_eq_true_iff_mem] at hIn ⊢
          exact List.Mem.tail _ hIn
        have hGe := stakeOf_mono us hSub
        have hLe := stakeOf_le_totalStake us (u.id :: us.map (fun x => x.id))
        simp only [List.map_cons, stakeOf, totalStake, List.contains_cons, beq_self_eq_true,
          Bool.true_or, ↓reduceIte]
        omega
    rw [hEq]
    omega
  obtain ⟨u, huMem, _, huHonest⟩ := quorum_has_honest vals byz (vals.map (fun x => x.id)) hByz hAllQuorum
  obtain ⟨idx, hIdx, hGet⟩ := List.getElem_of_mem huMem
  obtain ⟨v, hGe, hLt, hElec⟩ := roundRobin_hits_every_index vals hNe start idx hIdx
  refine ⟨v, hGe, hLt, ?_⟩
  rw [hElec, hGet]
  exact huHonest

end LeanSimplex
