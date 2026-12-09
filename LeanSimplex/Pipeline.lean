import LeanSimplex.Types

namespace LeanSimplex

/-! ### Depth-k Concurrent Speculative Execution Pipeline

Generalizes 1-deep speculative execution (`Optimizations.lean`) to an arbitrary-depth
concurrent pipeline (`inflight : List (Proposal × S)`, oldest-first) so validators can
speculatively execute views `h, h+1, ..., h+k-1` in flight over high-RTT WANs.

Key properties proved:
1. `pipeline_push_preserves_inv`: Appending a newly notarized proposal preserves state consistency.
2. `pipeline_commitHead_preserves_inv`: Finalizing the oldest in-flight proposal commits
   `exec committed p₀` and preserves the remaining `k - 1` speculative states without re-execution.
3. `pipeline_commitAll_eq_serial`: Draining all `k` in-flight proposals yields the EXACT same
   final committed state as serial execution `applySeq exec committed proposals`.
4. `pipeline_rollbackFrom_preserves_inv`: Rolling back from a nullified view `v` preserves
   `committed` and keeps the surviving prefix consistent. -/

/-- Serial execution of a list of proposals from a base state. -/
def applySeq {S : Type} (exec : S → Proposal → S) : S → List Proposal → S
  | base, [] => base
  | base, p :: ps => applySeq exec (exec base p) ps

/-- Depth-k speculative pipeline state (oldest in-flight proposal at the head of `inflight`). -/
structure DepthKPipeline (S : Type) where
  committed : S
  inflight  : List (Proposal × S) := []
  committedView : View := 0
  committedDigest : Digest := 0
  deriving Repr, BEq

/-- Current speculative tip state (last entry of `inflight`, or `committed` if empty). -/
def DepthKPipeline.tipState {S : Type} (st : DepthKPipeline S) : S :=
  match st.inflight.getLast? with
  | some (_, s) => s
  | none        => st.committed

/-- Inductive consistency invariant: every `(p, s)` in `inflight` equals `exec prev p`. -/
def InflightInv {S : Type} (exec : S → Proposal → S) : S → List (Proposal × S) → Prop
  | _, [] => True
  | prev, (p, s) :: rest => s = exec prev p ∧ InflightInv exec s rest

def DepthKPipeline.Inv {S : Type} (exec : S → Proposal → S) (st : DepthKPipeline S) : Prop :=
  InflightInv exec st.committed st.inflight

/-- Push a notarized child of the current tip. A mismatched parent leaves the pipeline unchanged. -/
def DepthKPipeline.pushNotarized {S : Type} (exec : S → Proposal → S)
    (st : DepthKPipeline S) (p : Proposal) : DepthKPipeline S :=
  let (tipView, tipDigest) :=
    match st.inflight.getLast? with
    | some (tip, _) => (tip.view, tip.digest)
    | none => (st.committedView, st.committedDigest)
  if p.parentView = tipView ∧ p.parentDigest = tipDigest ∧ tipView < p.view then
    { st with inflight := st.inflight ++ [(p, exec st.tipState p)] }
  else
    st

/-- Commit the oldest in-flight proposal upon `Finalization`, leaving remaining `k - 1` entries in flight. -/
def DepthKPipeline.commitHead {S : Type} (st : DepthKPipeline S) : DepthKPipeline S :=
  match st.inflight with
  | [] => st
  | (p, s) :: rest =>
    { committed := s, inflight := rest, committedView := p.view, committedDigest := p.digest }

/-- Drain an in-flight list structurally from `committed`. -/
def drainInflight {S : Type} : S → List (Proposal × S) → S
  | committed, [] => committed
  | _, (_, s) :: rest => drainInflight s rest

/-- Drain all in-flight proposals via repeated `commitHead`. -/
def DepthKPipeline.commitAll {S : Type} (st : DepthKPipeline S) : S :=
  drainInflight st.committed st.inflight

/-- Partial rollback on `Nullify(v)`: drop all in-flight proposals starting at the first
    entry with `p.view ≥ v`, preserving the valid prefix and leaving `committed` untouched. -/
def DepthKPipeline.rollbackFrom {S : Type} (st : DepthKPipeline S) (v : View) : DepthKPipeline S :=
  { st with inflight := st.inflight.takeWhile (fun (p, _) => decide (p.view < v)) }

/-! ### Helper Lemmas -/

private theorem getLast?_cons_eq {α : Type} (a : α) (as : List α) :
    (a :: as).getLast? = match as.getLast? with | some x => some x | none => some a := by
  cases as with
  | nil => rfl
  | cons b bs => rfl

private theorem inflightInv_append_single {S : Type} (exec : S → Proposal → S)
    (base : S) (xs : List (Proposal × S)) (p : Proposal)
    (hInv : InflightInv exec base xs) :
    InflightInv exec base
      (xs ++ [(p, exec (match xs.getLast? with | some (_, s) => s | none => base) p)]) := by
  induction xs generalizing base with
  | nil =>
    simp [InflightInv]
  | cons hd tl ih =>
    rcases hd with ⟨q, sq⟩
    simp only [InflightInv] at hInv
    obtain ⟨hSq, hRest⟩ := hInv
    simp only [List.cons_append, InflightInv]
    refine ⟨hSq, ?_⟩
    have hLast : (match ((q, sq) :: tl).getLast? with | some (_, s) => s | none => base) =
        (match tl.getLast? with | some (_, s) => s | none => sq) := by
      rw [getLast?_cons_eq]
      cases tl.getLast? <;> rfl
    rw [hLast]
    exact ih sq hRest

private theorem inflightInv_takeWhile {S : Type} (exec : S → Proposal → S)
    (base : S) (xs : List (Proposal × S)) (pred : Proposal × S → Bool)
    (hInv : InflightInv exec base xs) :
    InflightInv exec base (xs.takeWhile pred) := by
  induction xs generalizing base with
  | nil =>
    simp [InflightInv]
  | cons hd tl ih =>
    rcases hd with ⟨q, sq⟩
    simp only [InflightInv] at hInv
    obtain ⟨hSq, hRest⟩ := hInv
    simp only [List.takeWhile]
    cases pred (q, sq) with
    | false => simp [InflightInv]
    | true  => exact ⟨hSq, ih sq hRest⟩

/-! ### Main Depth-k Pipeline Theorems -/

/-- Theorem 1: Pushing a notarized proposal onto the depth-k pipeline preserves `Inv`. -/
theorem pipeline_push_preserves_inv {S : Type} (exec : S → Proposal → S)
    (st : DepthKPipeline S) (p : Proposal) (hInv : st.Inv exec) :
    (st.pushNotarized exec p).Inv exec := by
  unfold DepthKPipeline.Inv DepthKPipeline.pushNotarized DepthKPipeline.tipState
  dsimp only
  split
  · exact inflightInv_append_single exec st.committed st.inflight p hInv
  · exact hInv

/-- Theorem 2: Committing the oldest in-flight proposal commits `exec st.committed p₀` and
    preserves `Inv` for the entire remaining `k - 1` speculative suffix. -/
theorem pipeline_commitHead_preserves_inv {S : Type} (exec : S → Proposal → S)
    (st : DepthKPipeline S) (hInv : st.Inv exec) :
    (st.commitHead).Inv exec ∧
    (∀ p₀ s₀ rest, st.inflight = (p₀, s₀) :: rest → (st.commitHead).committed = exec st.committed p₀) := by
  unfold DepthKPipeline.Inv at hInv ⊢
  cases h : st.inflight with
  | nil =>
    refine ⟨?_, by intro _ _ _ hEq; cases hEq⟩
    simp [DepthKPipeline.commitHead, h, InflightInv]
  | cons hd tl =>
    rcases hd with ⟨p₀, s₀⟩
    rw [h] at hInv
    obtain ⟨hS₀, hRest⟩ := hInv
    refine ⟨?_, ?_⟩
    · simp only [DepthKPipeline.commitHead, h]
      exact hRest
    · intro p' s' rest' hEq
      cases hEq
      simp [DepthKPipeline.commitHead, h, hS₀]

/-- Theorem 3 (Pipeline Equivalence to Serial Execution):
    Draining all `k` in-flight speculative proposals via `commitAll` yields the EXACT same
    committed state as serial execution `applySeq exec st.committed (st.inflight.map Prod.fst)`. -/
theorem pipeline_commitAll_eq_serial {S : Type} (exec : S → Proposal → S)
    (st : DepthKPipeline S) (hInv : st.Inv exec) :
    st.commitAll = applySeq exec st.committed (st.inflight.map Prod.fst) := by
  rcases st with ⟨committed, inflight, committedView, committedDigest⟩
  unfold DepthKPipeline.Inv at hInv
  unfold DepthKPipeline.commitAll
  induction inflight generalizing committed with
  | nil =>
    simp [drainInflight, applySeq]
  | cons hd tl ih =>
    rcases hd with ⟨p, s⟩
    simp only [InflightInv] at hInv
    obtain ⟨hS, hRest⟩ := hInv
    simp only [drainInflight, List.map_cons, applySeq]
    rw [← hS]
    exact ih s hRest

/-- Theorem 4 (Partial Rollback Safety):
    Rolling back from a nullified view `v` leaves `committed` completely untouched AND
    preserves `Inv` for the surviving prefix `< v`. -/
theorem pipeline_rollbackFrom_preserves_inv {S : Type} (exec : S → Proposal → S)
    (st : DepthKPipeline S) (v : View) (hInv : st.Inv exec) :
    (st.rollbackFrom v).committed = st.committed ∧
    (st.rollbackFrom v).Inv exec := by
  refine ⟨rfl, ?_⟩
  unfold DepthKPipeline.Inv DepthKPipeline.rollbackFrom
  exact inflightInv_takeWhile exec st.committed st.inflight _ hInv

end LeanSimplex
