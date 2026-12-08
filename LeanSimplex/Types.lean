namespace LeanSimplex

/-- Monotonically increasing consensus view / round number (view 0 = genesis). -/
abbrev View := Nat

/-- Unique identifier for a validator in the active set. -/
abbrev ValidatorId := Nat

/-- Cryptographic digest (e.g., Blake3 / Poseidon2 / SHA-256 commitment). -/
abbrev Digest := Nat

/-- Stateful XMSS one-time signing slot / leaf index (relevant for `lean_xmss`). -/
abbrev XmssSlot := Nat

/-- A Commonware Simplex block proposal binding view, parent view, parent digest, and payload digest.
    Binding all four fields prevents the header-ambiguity bugs where two proposals share a
    post-state root but differ in ancestry or transaction commitment. -/
structure Proposal where
  view         : View
  parentView   : View
  parentDigest : Digest
  digest       : Digest
  deriving Repr, BEq, DecidableEq

/-- Domain-separated vote subjects mirroring `commonware_consensus::simplex::types::Subject`. -/
inductive Subject where
  | notarize (p : Proposal)
  | nullify  (v : View)
  | finalize (p : Proposal)
  deriving Repr, BEq, DecidableEq

/-- Domain separation: `Notarize`, `Nullify`, and `Finalize` subjects are pairwise disjoint. -/
theorem subject_notarize_ne_nullify (p : Proposal) (v : View) :
    Subject.notarize p ≠ Subject.nullify v := by
  intro h; cases h

theorem subject_finalize_ne_nullify (p : Proposal) (v : View) :
    Subject.finalize p ≠ Subject.nullify v := by
  intro h; cases h

theorem subject_notarize_ne_finalize (p₁ p₂ : Proposal) :
    Subject.notarize p₁ ≠ Subject.finalize p₂ := by
  intro h; cases h

/-- A signed vote emitted by a validator, carrying an optional stateful signing slot. -/
structure SignedVote where
  signer  : ValidatorId
  subject : Subject
  slot    : XmssSlot
  deriving Repr, BEq, DecidableEq

/-- Cryptographic evidence of Byzantine equivocation mirroring Commonware's `Activity` conflicts. -/
inductive ConflictEvidence where
  | conflictingNotarize (v : ValidatorId) (view : View) (p₁ p₂ : Proposal)
  | conflictingFinalize (v : ValidatorId) (view : View) (p₁ p₂ : Proposal)
  | nullifyFinalize     (v : ValidatorId) (view : View) (p : Proposal)
  deriving Repr, BEq, DecidableEq

/-- Validator entry with stake weight (generalizes equal-weight `3f+1` when all stakes = 1). -/
structure Validator where
  id    : ValidatorId
  stake : Nat
  deriving Repr, BEq, DecidableEq

end LeanSimplex
