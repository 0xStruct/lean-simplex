import LeanSimplex.Types
import LeanSimplex.Quorum
import LeanSimplex.Safety
import LeanSimplex.Batcher
import LeanSimplex.Liveness

namespace LeanSimplex

/-! ### Unpredictable VRF-Seeded Leader Election (`C-Simplex` / `lean_vrf`)

Formalizes VRF-seeded leader election (e.g., `bls12381_threshold` VRF or PQ `lean_vrf`)
where each view's randomness seed is deterministically derived from the unique certificate
of the previous view.

Key properties proved:
1. `vrfElector_mem`: Every elected leader belongs to the active validator committee `vals`.
2. `vrf_anti_grinding`: Because at most one proposal can be notarized per view under
   `ByzantineBound`, Byzantine validators cannot grind or fork the next view's VRF seed
   or leader assignment.
3. `vrf_eventual_finalization_after_gst`: Under a fair VRF oracle (hitting an honest
   leader within window `W`), post-GST finalization is guaranteed within `W` views. -/

abbrev VrfSeed := Nat

/-- Abstract Verifiable Random Function (unique output per `(seed, view)`). -/
structure VrfOracle where
  eval : VrfSeed → View → Nat

/-- Helper: non-empty list has positive length (local copy for self-contained proofs). -/
private theorem vrf_length_pos {α : Type} {l : List α} (h : l ≠ []) : l.length > 0 := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => exact Nat.succ_pos _

/-- VRF-seeded leader elector: maps `(seedOf v, v)` via `vrf.eval` into `vals`. -/
def vrfElector (vals : List Validator) (hNe : vals ≠ [])
    (vrf : VrfOracle) (seedOf : View → VrfSeed) (v : View) : ValidatorId :=
  have hLen : vals.length > 0 := vrf_length_pos hNe
  (vals[(vrf.eval (seedOf v) v) % vals.length]'(Nat.mod_lt _ hLen)).id

/-- Theorem 1: `vrfElector` always elects a validator in `vals`. -/
theorem vrfElector_mem (vals : List Validator) (hNe : vals ≠ [])
    (vrf : VrfOracle) (seedOf : View → VrfSeed) (v : View) :
    ∃ u ∈ vals, u.id = vrfElector vals hNe vrf seedOf v := by
  have hLen : vals.length > 0 := vrf_length_pos hNe
  let idx := (vrf.eval (seedOf v) v) % vals.length
  have hIdx : idx < vals.length := Nat.mod_lt _ hLen
  exact ⟨vals[idx]'hIdx, List.getElem_mem hIdx, rfl⟩

/-- Theorem 2 (Anti-Grinding / Unforkable Leader Assignment):
    If view `v + 1`'s VRF seed is derived from the notarized proposal at view `v`
    (`deriveSeed prevSeed p`), then under `ByzantineBound` and `HonestRules`, any two
    notarizations observed at view `v` produce the EXACT SAME VRF seed and leader for `v + 1`. -/
theorem vrf_anti_grinding
    {H : VoteHistory} {vals : List Validator} (hNe : vals ≠ []) {byz : List ValidatorId}
    (hByz : ByzantineBound vals byz) (hRules : HonestRules H vals byz)
    (vrf : VrfOracle) (deriveSeed : VrfSeed → Proposal → VrfSeed) (prevSeed : VrfSeed)
    {p₁ p₂ : Proposal}
    (hNot₁ : IsNotarized H vals p₁) (hNot₂ : IsNotarized H vals p₂)
    (hView : p₁.view = p₂.view) (nextView : View) :
    deriveSeed prevSeed p₁ = deriveSeed prevSeed p₂ ∧
    vrfElector vals hNe vrf (fun _ => deriveSeed prevSeed p₁) nextView =
      vrfElector vals hNe vrf (fun _ => deriveSeed prevSeed p₂) nextView := by
  have hEq : p₁ = p₂ := notarization_unique_per_view hByz hRules hNot₁ hNot₂ hView
  subst hEq
  exact ⟨rfl, rfl⟩

/-- Theorem 3 (Post-GST Liveness with Fair VRF Elector):
    If `vrfElector` hits an honest validator within a window of `W` views starting at `start`,
    then post-GST finalization is guaranteed within `W` views (and within `3Δ` of entering
    that honest-leader view). -/
theorem vrf_eventual_finalization_after_gst
    {vals : List Validator} (hNe : vals ≠ []) {byz : List ValidatorId} {H : VoteHistory}
    (ex : TimedExecution vals byz H)
    (vrf : VrfOracle) (seedOf : View → VrfSeed)
    (hElec : ex.elector = vrfElector vals hNe vrf seedOf)
    (hStrict : StrictByzantineBound vals byz)
    (start W : View)
    (hFair : ∃ h, start ≤ h ∧ h < start + W ∧
      byz.contains (vrfElector vals hNe vrf seedOf h) = false)
    (hPostGst : ∀ h, start ≤ h → ex.params.gst ≤ ex.firstEnter h)
    (hCert : ∀ h id, start ≤ h → byz.contains id = false → H.certified id (ex.proposalOf h)) :
    ∃ h, start ≤ h ∧ h < start + W ∧
      IsFinalized H vals (ex.proposalOf h) ∧
      ∀ id, byz.contains id = false →
        ex.finalizeTime id h ≤ ex.firstEnter h + 3 * ex.params.delta := by
  obtain ⟨h, hGe, hLt, hHonLeader⟩ := hFair
  rw [← hElec] at hHonLeader
  obtain ⟨hFin, hBound⟩ :=
    good_view_finalizes ex hStrict h (hPostGst h hGe) hHonLeader (fun id hHon => hCert h id hGe hHon)
  exact ⟨h, hGe, hLt, hFin, hBound⟩

end LeanSimplex
