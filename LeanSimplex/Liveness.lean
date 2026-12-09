import LeanSimplex.Types
import LeanSimplex.Quorum
import LeanSimplex.Safety
import LeanSimplex.Batcher

namespace LeanSimplex

/-! ### Partial-Synchrony Liveness Proofs (Post-GST View Sync & Good-View Finalization)

Safety (`Safety.lean`) requires only `3 * stakeOf vals byz ≤ totalStake vals` and no timing
assumptions. Liveness requires:
1. Strict `< 1/3` Byzantine stake (`3 * stakeOf vals byz < totalStake vals`) so honest nodes
   alone form a `> 2/3` quorum;
2. Partial synchrony: after `GST`, all honest-to-honest messages arrive within `Δ`;
3. View timer `timerDuration > 3 * Δ` so a good view (honest leader + `certify = true`)
   collects `Notarization` and emits `Finalize` strictly before any honest timer fires. -/

/-- Strict BFT liveness bound: Byzantine stake is strictly less than 1/3 of total stake,
    ensuring honest validators alone hold strictly more than 2/3 of total stake. -/
def StrictByzantineBound (vals : List Validator) (byz : List ValidatorId) : Prop :=
  3 * stakeOf vals byz < totalStake vals

/-- Extract the IDs of all non-Byzantine validators in `vals`. -/
def honestIds (vals : List Validator) (byz : List ValidatorId) : List ValidatorId :=
  (vals.filter (fun v => !byz.contains v.id)).map (fun v => v.id)

/-- Helper: every validator in `vals` is either in `byz` or in `honestIds vals byz`. -/
theorem mem_honestIds_of_not_byz (vals : List Validator) (byz : List ValidatorId)
    {v : Validator} (hvMem : v ∈ vals) (hvHon : byz.contains v.id = false) :
    (honestIds vals byz).contains v.id = true := by
  unfold honestIds
  rw [contains_eq_true_iff_mem, List.mem_map]
  refine ⟨v, ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨hvMem, by rw [hvHon]; rfl⟩

/-- Helper: every ID in `honestIds vals byz` is non-Byzantine. -/
theorem not_byz_of_mem_honestIds (vals : List Validator) (byz : List ValidatorId)
    {id : ValidatorId} (hIn : (honestIds vals byz).contains id = true) :
    byz.contains id = false := by
  unfold honestIds at hIn
  rw [contains_eq_true_iff_mem, List.mem_map] at hIn
  obtain ⟨v, hvFilt, hvId⟩ := hIn
  rw [List.mem_filter] at hvFilt
  rw [← hvId]
  simpa using hvFilt.2

/-- Partition identity: `stakeOf vals (honestIds vals byz) + stakeOf vals byz ≥ totalStake vals`. -/
theorem stakeOf_honest_add_byz_ge (vals : List Validator) (byz : List ValidatorId) :
    stakeOf vals (honestIds vals byz) + stakeOf vals byz ≥ totalStake vals := by
  suffices hGen : ∀ full : List Validator, (∀ v ∈ vals, v ∈ full) →
      stakeOf vals (honestIds full byz) + stakeOf vals byz ≥ totalStake vals by
    exact hGen vals (fun _ h => h)
  induction vals with
  | nil =>
    intro _ _
    simp [stakeOf, totalStake]
  | cons v vs ih =>
    intro full hSub
    simp only [stakeOf, totalStake]
    have hvFull : v ∈ full := hSub v (List.Mem.head vs)
    have hRest := ih full (fun u hu => hSub u (List.Mem.tail v hu))
    cases hb : byz.contains v.id with
    | true =>
      cases (honestIds full byz).contains v.id <;> simp <;> omega
    | false =>
      have hHon : (honestIds full byz).contains v.id = true :=
        mem_honestIds_of_not_byz full byz hvFull hb
      rw [hHon]
      simp only [↓reduceIte]
      omega

/-- Under `StrictByzantineBound`, the honest validators alone form a valid `> 2/3` quorum. -/
theorem honest_validators_form_quorum
    (vals : List Validator) (byz : List ValidatorId)
    (hStrict : StrictByzantineBound vals byz) :
    IsQuorum vals (honestIds vals byz) := by
  unfold IsQuorum
  unfold StrictByzantineBound at hStrict
  have hPart := stakeOf_honest_add_byz_ge vals byz
  omega

/-- Partial-synchrony timing parameters. -/
structure TimingParams where
  gst           : Nat
  delta         : Nat
  timerDuration : Nat
  /-- Timer must exceed 3 network hops (`enter → propose → notarize → see QC`) to avoid
      premature nullification in an honest-leader view. -/
  timer_gt_three_delta : timerDuration > 3 * delta

/-- Timed execution trace over a validator set and vote history. -/
structure TimedExecution (vals : List Validator) (byz : List ValidatorId) (H : VoteHistory) where
  params       : TimingParams
  elector      : Elector
  /-- Time at which validator `id` enters view `h`. -/
  enterTime    : ValidatorId → View → Nat
  /-- Proposal broadcast by the leader of view `h`, and the time it was proposed. -/
  proposalOf   : View → Proposal
  proposal_view : ∀ h, (proposalOf h).view = h
  proposeTime  : View → Nat
  /-- Time at which validator `id` broadcasts `Notarize` for `proposalOf h`. -/
  notarizeTime : ValidatorId → View → Nat
  /-- Time at which validator `id` observes `Notarization(proposalOf h)`. -/
  seeNotarized : ValidatorId → View → Nat
  /-- Time at which validator `id` broadcasts `Finalize` for `proposalOf h`. -/
  finalizeTime : ValidatorId → View → Nat
  /-- Earliest time any honest validator enters view `h`. -/
  firstEnter   : View → Nat
  /-- `firstEnter h` is a lower bound on every honest validator's entry time into view `h`. -/
  firstEnter_le :
    ∀ id h, byz.contains id = false → firstEnter h ≤ enterTime id h
  /-- Post-GST View Synchronization: once the first honest validator enters view `h` at
      `t₀ ≥ gst`, certificate gossip brings all honest validators into view `h` by `t₀ + Δ`. -/
  view_sync :
    ∀ id h, byz.contains id = false → params.gst ≤ firstEnter h →
      enterTime id h ≤ firstEnter h + params.delta
  /-- Honest Leader Proposal: if `elector h` is honest, it proposes immediately on entering `h`. -/
  honest_leader_proposes :
    ∀ h, byz.contains (elector h) = false →
      proposeTime h ≤ enterTime (elector h) h
  /-- Honest Notarize: after GST, every honest validator receives the honest leader's proposal
      within `Δ` and immediately casts `Notarize(proposalOf h)`. -/
  honest_notarizes_on_proposal :
    ∀ id h, byz.contains id = false →
      byz.contains (elector h) = false →
      params.gst ≤ firstEnter h →
      H.votedNotarize id (proposalOf h) ∧
      notarizeTime id h ≤ proposeTime h + params.delta
  /-- Honest Notarization Delivery: if every honest validator casts `Notarize(proposalOf h)`
      by time `t`, then every honest validator observes `Notarization(proposalOf h)` by `t + Δ`. -/
  honest_sees_notarization :
    ∀ id h t, byz.contains id = false →
      params.gst ≤ firstEnter h →
      (∀ u, byz.contains u = false → notarizeTime u h ≤ t) →
      seeNotarized id h ≤ t + params.delta
  /-- Honest Finalize Before Timeout: if an honest validator observes `Notarization(proposalOf h)`
      strictly before its local view timer fires (`enterTime id h + timerDuration`) and
      `certify` holds, it casts `Finalize(proposalOf h)` immediately. -/
  honest_finalizes_before_timeout :
    ∀ id h, byz.contains id = false →
      seeNotarized id h < enterTime id h + params.timerDuration →
      H.certified id (proposalOf h) →
      H.votedFinalize id (proposalOf h) ∧ finalizeTime id h ≤ seeNotarized id h

/-- Good-View Finalization Theorem:
    In any view `h` entered after `GST` with an honest leader and honest `certify = true`,
    every honest validator observes `Notarization` before its timer fires, casts `Finalize`
    by `firstEnter h + 3Δ`, and `proposalOf h` achieves `IsFinalized`. -/
theorem good_view_finalizes
    {vals : List Validator} {byz : List ValidatorId} {H : VoteHistory}
    (ex : TimedExecution vals byz H)
    (hStrict : StrictByzantineBound vals byz)
    (h : View)
    (hPostGst : ex.params.gst ≤ ex.firstEnter h)
    (hHonLeader : byz.contains (ex.elector h) = false)
    (hCert : ∀ id, byz.contains id = false → H.certified id (ex.proposalOf h)) :
    IsFinalized H vals (ex.proposalOf h) ∧
    ∀ id, byz.contains id = false →
      ex.finalizeTime id h ≤ ex.firstEnter h + 3 * ex.params.delta := by
  have hLeaderEnter : ex.enterTime (ex.elector h) h ≤ ex.firstEnter h + ex.params.delta :=
    ex.view_sync (ex.elector h) h hHonLeader hPostGst
  have hPropTime : ex.proposeTime h ≤ ex.firstEnter h + ex.params.delta :=
    Nat.le_trans (ex.honest_leader_proposes h hHonLeader) hLeaderEnter
  have hAllNot : ∀ u, byz.contains u = false →
      ex.notarizeTime u h ≤ ex.firstEnter h + 2 * ex.params.delta := by
    intro u huHon
    have hNot := (ex.honest_notarizes_on_proposal u h huHon hHonLeader hPostGst).2
    omega
  have hAllFin : ∀ id, byz.contains id = false →
      H.votedFinalize id (ex.proposalOf h) ∧
      ex.finalizeTime id h ≤ ex.firstEnter h + 3 * ex.params.delta := by
    intro id hIdHon
    have hSee : ex.seeNotarized id h ≤ ex.firstEnter h + 3 * ex.params.delta := by
      have hDel := ex.honest_sees_notarization id h (ex.firstEnter h + 2 * ex.params.delta)
        hIdHon hPostGst hAllNot
      omega
    have hFirstLe : ex.firstEnter h ≤ ex.enterTime id h := ex.firstEnter_le id h hIdHon
    have hTimerGt := ex.params.timer_gt_three_delta
    have hBeforeTimeout : ex.seeNotarized id h < ex.enterTime id h + ex.params.timerDuration := by
      omega
    obtain ⟨hVote, hFinTime⟩ :=
      ex.honest_finalizes_before_timeout id h hIdHon hBeforeTimeout (hCert id hIdHon)
    exact ⟨hVote, Nat.le_trans hFinTime hSee⟩
  refine ⟨?_, fun id hHon => (hAllFin id hHon).2⟩
  refine ⟨honestIds vals byz, honest_validators_form_quorum vals byz hStrict, ?_⟩
  intro id hIn
  exact (hAllFin id (not_byz_of_mem_honestIds vals byz hIn)).1

/-- Eventual Finalization After GST (Round-Robin Elector):
    Starting from any view `start` already past `GST` (with monotonically non-decreasing
    `firstEnter`), within at most `vals.length` views the protocol hits an honest-leader view
    `h` and finalizes `proposalOf h` within `3Δ` of entering view `h`. -/
theorem eventual_finalization_after_gst
    {vals : List Validator} (hNe : vals ≠ []) {byz : List ValidatorId} {H : VoteHistory}
    (ex : TimedExecution vals byz H)
    (hElec : ex.elector = roundRobinElector vals hNe)
    (hTotalPos : totalStake vals > 0)
    (hStrict : StrictByzantineBound vals byz)
    (start : View)
    (hPostGst : ∀ h, start ≤ h → ex.params.gst ≤ ex.firstEnter h)
    (hCert : ∀ h id, start ≤ h → byz.contains id = false → H.certified id (ex.proposalOf h)) :
    ∃ h, start ≤ h ∧ h < start + vals.length ∧
      IsFinalized H vals (ex.proposalOf h) ∧
      ∀ id, byz.contains id = false →
        ex.finalizeTime id h ≤ ex.firstEnter h + 3 * ex.params.delta := by
  have hByz : ByzantineBound vals byz := Nat.le_of_lt hStrict
  obtain ⟨h, hGe, hLt, hHonLeader⟩ :=
    roundRobin_elects_honest_in_window vals hNe byz hTotalPos hByz start
  rw [← hElec] at hHonLeader
  obtain ⟨hFin, hBound⟩ :=
    good_view_finalizes ex hStrict h (hPostGst h hGe) hHonLeader (fun id hHon => hCert h id hGe hHon)
  exact ⟨h, hGe, hLt, hFin, hBound⟩

end LeanSimplex
