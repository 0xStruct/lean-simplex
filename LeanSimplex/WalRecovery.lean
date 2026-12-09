import LeanSimplex.Types

namespace LeanSimplex

/-- Replica replay record. Signing records are persisted before broadcasting a vote.
    Minimal-WAL mode keeps certification records only until a crash. -/
inductive WalRecord where
  | notarize (p : Proposal) (slot : XmssSlot)
  | certify  (p : Proposal) (ok : Bool)
  | finalize (p : Proposal) (slot : XmssSlot)
  | nullify  (v : View) (slot : XmssSlot)
  deriving Repr, BEq, DecidableEq

/-- Extract the XMSS signing slot consumed by a WAL record, if any (`certify` does not sign). -/
def WalRecord.xmssSlot? : WalRecord → Option XmssSlot
  | .notarize _ s => some s
  | .certify  _ _ => none
  | .finalize _ s => some s
  | .nullify  _ s => some s

/-- Extract the vote subject signed by a WAL record, if any. -/
def WalRecord.subject? : WalRecord → Option Subject
  | .notarize p _ => some (.notarize p)
  | .certify  _ _ => none
  | .finalize p _ => some (.finalize p)
  | .nullify  v _ => some (.nullify v)

/-- Per-view volatile state mirroring `commonware_consensus::simplex::actors::voter::Round`. -/
structure RoundState where
  notarized : Option Proposal := none
  certified : Option (Proposal × Bool) := none
  finalized : Option Proposal := none
  nullified : Bool := false
  deriving Repr, BEq, DecidableEq

/-- Apply a single WAL record to the volatile per-view round map. -/
def applyWalRecord (rounds : View → RoundState) (r : WalRecord) : View → RoundState :=
  match r with
  | .notarize p _ =>
    fun v => if v == p.view then { rounds v with notarized := some p } else rounds v
  | .certify p ok =>
    fun v => if v == p.view then { rounds v with certified := some (p, ok) } else rounds v
  | .finalize p _ =>
    fun v => if v == p.view then { rounds v with finalized := some p } else rounds v
  | .nullify h _ =>
    fun v => if v == h then { rounds v with nullified := true } else rounds v

/-- Replay a WAL (stored newest-first) to reconstruct volatile `RoundState` after a crash. -/
def replayRounds : List WalRecord → (View → RoundState)
  | [] => fun _ => {}
  | r :: rs => applyWalRecord (replayRounds rs) r

/-- Reconstruct the next safe XMSS signing slot from the durable WAL (strictly above all used slots). -/
def walNextSlot : List WalRecord → XmssSlot
  | [] => 0
  | r :: rs =>
    match r.xmssSlot? with
    | some s => max (s + 1) (walNextSlot rs)
    | none   => walNextSlot rs

/-- Retain exactly the signing records, which are durable in minimal-WAL mode. -/
def stripNonSigningWal (wal : List WalRecord) : List WalRecord :=
  wal.filter (fun r => r.xmssSlot?.isSome)

theorem minimal_wal_preserves_xmss_watermark (wal : List WalRecord) :
    walNextSlot (stripNonSigningWal wal) = walNextSlot wal := by
  induction wal with
  | nil => rfl
  | cons r rs ih =>
    cases hr : r.xmssSlot? <;> simp [stripNonSigningWal, walNextSlot, hr, ← ih]

theorem minimal_wal_retains_signing_records (wal : List WalRecord) (r : WalRecord) (s : XmssSlot)
    (hMem : r ∈ wal) (hSlot : r.xmssSlot? = some s) :
    r ∈ stripNonSigningWal wal := by
  simp [stripNonSigningWal, hMem, hSlot]

private theorem replayRounds_stripNonSigningWal (wal : List WalRecord) (h : View) :
    replayRounds (stripNonSigningWal wal) h = { replayRounds wal h with certified := none } := by
  induction wal with
  | nil => rfl
  | cons r rs ih =>
    simp only [stripNonSigningWal, WalRecord.xmssSlot?, Option.isSome] at ih
    cases r <;>
      simp only [stripNonSigningWal, List.filter_cons, WalRecord.xmssSlot?, Option.isSome,
        Bool.true_eq, ↓reduceIte, Bool.false_eq_true, replayRounds, applyWalRecord] <;>
      rw [ih] <;> split <;> rfl

/-- Replica state with volatile rounds, the replay log, the XMSS watermark, and execution history. -/
structure ReplicaState where
  id           : ValidatorId
  rounds       : View → RoundState
  wal          : List WalRecord
  nextXmssSlot : XmssSlot
  emitted      : List SignedVote
  /-- Ghost history of successful certifications, which remains available to the proof
      after their volatile records are lost. Voting guards consult only `rounds`. -/
  certifiedHistory : List Proposal := []

/-- Fresh genesis replica state. -/
def ReplicaState.init (id : ValidatorId) : ReplicaState :=
  { id := id
    rounds := fun _ => {}
    wal := []
    nextXmssSlot := 0
    emitted := [] }

/-- Crash-recovery transition: wipes all volatile state (`rounds`, `nextXmssSlot`) and
    reconstructs them strictly from `st.wal`, while `st.emitted` (already on the wire) persists. -/
def ReplicaState.recover (st : ReplicaState) : ReplicaState :=
  { st with
    rounds := replayRounds st.wal
    nextXmssSlot := walNextSlot st.wal }

/-- Recover only durable signing records while preserving the execution's ghost history. -/
def ReplicaState.recoverMinimal (st : ReplicaState) : ReplicaState :=
  { st with wal := stripNonSigningWal st.wal }.recover

/-- Events handled by the executable replica state machine. -/
inductive ReplicaEvent where
  | doNotarize (p : Proposal)
  | doCertify  (p : Proposal) (ok : Bool)
  | doFinalize (p : Proposal)
  | doNullify  (v : View)
  | crashAndRecover
  | crashAndRecoverMinimal
  deriving Repr, BEq, DecidableEq

/-- Executable Commonware Simplex replica transition function with write-before-send WAL
    and monotonic stateful XMSS slot allocation. -/
def ReplicaState.step (st : ReplicaState) (ev : ReplicaEvent) : ReplicaState :=
  match ev with
  | .doNotarize p =>
    let rs := st.rounds p.view
    if rs.notarized.isNone then
      let slot := st.nextXmssSlot
      let entry := WalRecord.notarize p slot
      let vote : SignedVote := { signer := st.id, subject := .notarize p, slot := slot }
      { st with
        rounds := applyWalRecord st.rounds entry
        wal := entry :: st.wal
        nextXmssSlot := slot + 1
        emitted := vote :: st.emitted }
    else
      st
  | .doCertify p ok =>
    let rs := st.rounds p.view
    if rs.certified.isNone then
      let entry := WalRecord.certify p ok
      { st with
        rounds := applyWalRecord st.rounds entry
        wal := entry :: st.wal
        certifiedHistory := if ok then p :: st.certifiedHistory else st.certifiedHistory }
    else
      st
  | .doFinalize p =>
    let rs := st.rounds p.view
    if !rs.nullified && rs.finalized.isNone && decide (rs.certified = some (p, true)) then
      let slot := st.nextXmssSlot
      let entry := WalRecord.finalize p slot
      let vote : SignedVote := { signer := st.id, subject := .finalize p, slot := slot }
      { st with
        rounds := applyWalRecord st.rounds entry
        wal := entry :: st.wal
        nextXmssSlot := slot + 1
        emitted := vote :: st.emitted }
    else
      st
  | .doNullify v =>
    let rs := st.rounds v
    if !rs.nullified && rs.finalized.isNone then
      let slot := st.nextXmssSlot
      let entry := WalRecord.nullify v slot
      let vote : SignedVote := { signer := st.id, subject := .nullify v, slot := slot }
      { st with
        rounds := applyWalRecord st.rounds entry
        wal := entry :: st.wal
        nextXmssSlot := slot + 1
        emitted := vote :: st.emitted }
    else
      st
  | .crashAndRecover =>
    st.recover
  | .crashAndRecoverMinimal =>
    st.recoverMinimal

/-- Run a sequence of events (including arbitrary crashes) from an initial state. -/
def ReplicaState.runTrace (st : ReplicaState) : List ReplicaEvent → ReplicaState
  | [] => st
  | ev :: evs => (st.step ev).runTrace evs

/-! ### Crash-Recovery & Stateful-XMSS Safety Invariants -/

/-- Inductive invariant linking volatile `rounds`, durable `wal`, `nextXmssSlot`, and `emitted`. -/
structure ReplicaInv (st : ReplicaState) : Prop where
  /-- Volatile round state always matches WAL replay. -/
  rounds_eq_replay : st.rounds = replayRounds st.wal
  /-- Volatile XMSS watermark always matches WAL watermark. -/
  slot_eq_wal : st.nextXmssSlot = walNextSlot st.wal
  /-- Every emitted vote was persisted to the WAL before broadcast. -/
  emitted_in_wal :
    ∀ v ∈ st.emitted,
      v.signer = st.id ∧
      ∃ r ∈ st.wal, r.subject? = some v.subject ∧ r.xmssSlot? = some v.slot
  /-- Every notarized proposal in `wal` is reflected in `rounds`. -/
  wal_notarize_reflected :
    ∀ p s, WalRecord.notarize p s ∈ st.wal → (st.rounds p.view).notarized.isSome = true
  /-- Every finalized proposal in `wal` is reflected in `rounds`. -/
  wal_finalize_reflected :
    ∀ p s, WalRecord.finalize p s ∈ st.wal → (st.rounds p.view).finalized.isSome = true
  /-- Every nullified view in `wal` is reflected in `rounds`. -/
  wal_nullify_reflected :
    ∀ h s, WalRecord.nullify h s ∈ st.wal → (st.rounds h).nullified = true
  /-- Every `certified = some (p, true)` in `rounds` came from a `certify p true` WAL record. -/
  rounds_certified_in_wal :
    ∀ h p, (st.rounds h).certified = some (p, true) → WalRecord.certify p true ∈ st.wal
  /-- Every successful certification in the replay log was recorded in the execution history. -/
  wal_certification_recorded :
    ∀ p, WalRecord.certify p true ∈ st.wal → p ∈ st.certifiedHistory
  /-- No two `notarize` WAL records in the same view have different proposals. -/
  wal_unique_notarize :
    ∀ p₁ s₁ p₂ s₂,
      WalRecord.notarize p₁ s₁ ∈ st.wal → WalRecord.notarize p₂ s₂ ∈ st.wal →
      p₁.view = p₂.view → p₁ = p₂
  /-- No two `finalize` WAL records in the same view have different proposals. -/
  wal_unique_finalize :
    ∀ p₁ s₁ p₂ s₂,
      WalRecord.finalize p₁ s₁ ∈ st.wal → WalRecord.finalize p₂ s₂ ∈ st.wal →
      p₁.view = p₂.view → p₁ = p₂
  /-- No view has both a `nullify` and a `finalize` WAL record. -/
  wal_nullify_finalize_mutex :
    ∀ p s₁ s₂,
      WalRecord.finalize p s₁ ∈ st.wal → WalRecord.nullify p.view s₂ ∈ st.wal → False
  /-- Every `finalize` WAL record has a successful certification in the execution history. -/
  wal_finalize_certified :
    ∀ p s, WalRecord.finalize p s ∈ st.wal → p ∈ st.certifiedHistory
  /-- All signing slots recorded in `wal` are strictly below `walNextSlot st.wal`. -/
  wal_slots_lt_next :
    ∀ r ∈ st.wal, ∀ s, r.xmssSlot? = some s → s < walNextSlot st.wal
  /-- Stateful XMSS invariant: no two WAL records with different subjects ever share a slot. -/
  wal_xmss_slot_unique :
    ∀ r₁ ∈ st.wal, ∀ r₂ ∈ st.wal, ∀ s,
      r₁.xmssSlot? = some s → r₂.xmssSlot? = some s → r₁ = r₂

/-- Helper: `walNextSlot` upper-bounds every signing slot in the WAL. -/
theorem walNextSlot_gt_mem (wal : List WalRecord) :
    ∀ r ∈ wal, ∀ s, r.xmssSlot? = some s → s < walNextSlot wal := by
  induction wal with
  | nil =>
    intro r hr; cases hr
  | cons a as ih =>
    intro r hr s hs
    simp only [walNextSlot]
    cases hr with
    | head =>
      rw [hs]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_max_left _ _)
    | tail _ hMem =>
      have hLt := ih r hMem s hs
      cases ha : a.xmssSlot? with
      | none => exact hLt
      | some sa => exact Nat.lt_of_lt_of_le hLt (Nat.le_max_right _ _)

/-- The initial replica state satisfies `ReplicaInv`. -/
theorem ReplicaInv.init (id : ValidatorId) : ReplicaInv (ReplicaState.init id) where
  rounds_eq_replay := rfl
  slot_eq_wal := rfl
  emitted_in_wal := by intro v hv; cases hv
  wal_notarize_reflected := by intro _ _ h; cases h
  wal_finalize_reflected := by intro _ _ h; cases h
  wal_nullify_reflected := by intro _ _ h; cases h
  rounds_certified_in_wal := by intro h p hc; simp [ReplicaState.init] at hc
  wal_certification_recorded := by intro _ h; cases h
  wal_unique_notarize := by intro _ _ _ _ h; cases h
  wal_unique_finalize := by intro _ _ _ _ h; cases h
  wal_nullify_finalize_mutex := by intro _ _ _ h; cases h
  wal_finalize_certified := by intro _ _ h; cases h
  wal_slots_lt_next := by intro _ h; cases h
  wal_xmss_slot_unique := by intro _ h; cases h

/-- Helper: `applyWalRecord` preserves `notarized.isSome`, `finalized.isSome`, and `nullified`. -/
private theorem applyWalRecord_preserves_notarized (rounds : View → RoundState) (r : WalRecord) (h : View)
    (hSome : (rounds h).notarized.isSome = true) :
    (applyWalRecord rounds r h).notarized.isSome = true := by
  cases r with
  | notarize p s =>
    simp only [applyWalRecord]
    by_cases hEq : (h == p.view) = true <;> simp [hEq, hSome]
  | certify p ok =>
    simp only [applyWalRecord]
    by_cases hEq : (h == p.view) = true <;> simp [hEq, hSome]
  | finalize p s =>
    simp only [applyWalRecord]
    by_cases hEq : (h == p.view) = true <;> simp [hEq, hSome]
  | nullify v s =>
    simp only [applyWalRecord]
    by_cases hEq : (h == v) = true <;> simp [hEq, hSome]

private theorem applyWalRecord_preserves_finalized (rounds : View → RoundState) (r : WalRecord) (h : View)
    (hSome : (rounds h).finalized.isSome = true) :
    (applyWalRecord rounds r h).finalized.isSome = true := by
  cases r with
  | notarize p s =>
    simp only [applyWalRecord]
    by_cases hEq : (h == p.view) = true <;> simp [hEq, hSome]
  | certify p ok =>
    simp only [applyWalRecord]
    by_cases hEq : (h == p.view) = true <;> simp [hEq, hSome]
  | finalize p s =>
    simp only [applyWalRecord]
    by_cases hEq : (h == p.view) = true <;> simp [hEq, hSome]
  | nullify v s =>
    simp only [applyWalRecord]
    by_cases hEq : (h == v) = true <;> simp [hEq, hSome]

private theorem applyWalRecord_preserves_nullified (rounds : View → RoundState) (r : WalRecord) (h : View)
    (hNull : (rounds h).nullified = true) :
    (applyWalRecord rounds r h).nullified = true := by
  cases r with
  | notarize p s =>
    simp only [applyWalRecord]
    by_cases hEq : (h == p.view) = true <;> simp [hEq, hNull]
  | certify p ok =>
    simp only [applyWalRecord]
    by_cases hEq : (h == p.view) = true <;> simp [hEq, hNull]
  | finalize p s =>
    simp only [applyWalRecord]
    by_cases hEq : (h == p.view) = true <;> simp [hEq, hNull]
  | nullify v s =>
    simp only [applyWalRecord]
    by_cases hEq : (h == v) = true <;> simp [hEq, hNull]

/-- Every `ReplicaState.step`—including `crashAndRecover`—preserves `ReplicaInv`. -/
theorem ReplicaInv.step {st : ReplicaState} (hInv : ReplicaInv st) (ev : ReplicaEvent) :
    ReplicaInv (st.step ev) := by
  cases ev with
  | crashAndRecover =>
    -- Crash wipes volatile state and replays from `st.wal`, which by `hInv` is identical!
    have hEq : st.recover = st := by
      cases st with
      | mk id rounds wal nextXmssSlot emitted certifiedHistory =>
        have hr := hInv.rounds_eq_replay
        have hs := hInv.slot_eq_wal
        simp only at hr hs
        simp only [ReplicaState.recover, hr, hs]
    simpa [ReplicaState.step, hEq] using hInv
  | crashAndRecoverMinimal =>
    have inWal : ∀ {r}, r ∈ stripNonSigningWal st.wal → r ∈ st.wal :=
      fun h => (List.mem_filter.mp h).1
    have recoveredRound (h : View) :
        (st.recoverMinimal.rounds h) = { st.rounds h with certified := none } := by
      simp only [ReplicaState.recoverMinimal, ReplicaState.recover,
        replayRounds_stripNonSigningWal, hInv.rounds_eq_replay]
    change ReplicaInv st.recoverMinimal
    exact {
      rounds_eq_replay := rfl
      slot_eq_wal := rfl
      emitted_in_wal := by
        intro v hv
        obtain ⟨hId, r, hr, hSubject, hSlot⟩ := hInv.emitted_in_wal v hv
        exact ⟨hId, r, minimal_wal_retains_signing_records _ _ _ hr hSlot, hSubject, hSlot⟩
      wal_notarize_reflected := by
        intro p s hp
        rw [recoveredRound]
        exact hInv.wal_notarize_reflected p s (inWal hp)
      wal_finalize_reflected := by
        intro p s hp
        rw [recoveredRound]
        exact hInv.wal_finalize_reflected p s (inWal hp)
      wal_nullify_reflected := by
        intro h s hh
        rw [recoveredRound]
        exact hInv.wal_nullify_reflected h s (inWal hh)
      rounds_certified_in_wal := by
        intro h p hc
        rw [recoveredRound] at hc
        cases hc
      wal_certification_recorded := fun p hp => hInv.wal_certification_recorded p (inWal hp)
      wal_unique_notarize := fun _ _ _ _ h₁ h₂ => hInv.wal_unique_notarize _ _ _ _ (inWal h₁) (inWal h₂)
      wal_unique_finalize := fun _ _ _ _ h₁ h₂ => hInv.wal_unique_finalize _ _ _ _ (inWal h₁) (inWal h₂)
      wal_nullify_finalize_mutex := fun _ _ _ h₁ h₂ =>
        hInv.wal_nullify_finalize_mutex _ _ _ (inWal h₁) (inWal h₂)
      wal_finalize_certified := fun _ _ hp => hInv.wal_finalize_certified _ _ (inWal hp)
      wal_slots_lt_next := walNextSlot_gt_mem _
      wal_xmss_slot_unique := fun _ h₁ _ h₂ => hInv.wal_xmss_slot_unique _ (inWal h₁) _ (inWal h₂)
    }
  | doNotarize p =>
    simp only [ReplicaState.step]
    split
    · rename_i hNone
      have hSlotEq : st.nextXmssSlot = walNextSlot st.wal := hInv.slot_eq_wal
      have hMax : max (st.nextXmssSlot + 1) (walNextSlot st.wal) = st.nextXmssSlot + 1 := by
        rw [hSlotEq]
        exact Nat.max_eq_left (Nat.le_succ _)
      refine {
        rounds_eq_replay := by simp [replayRounds, hInv.rounds_eq_replay]
        slot_eq_wal := by simp [walNextSlot, WalRecord.xmssSlot?, hMax]
        emitted_in_wal := by
          intro v hv
          cases hv with
          | head =>
            exact ⟨rfl, WalRecord.notarize p st.nextXmssSlot, List.Mem.head _, rfl, rfl⟩
          | tail _ hMem =>
            obtain ⟨hId, r, hrMem, hSub, hSl⟩ := hInv.emitted_in_wal v hMem
            exact ⟨hId, r, List.Mem.tail _ hrMem, hSub, hSl⟩
        wal_notarize_reflected := by
          intro q s hq
          cases hq with
          | head => simp [applyWalRecord]
          | tail _ hMem =>
            exact applyWalRecord_preserves_notarized _ _ _ (hInv.wal_notarize_reflected q s hMem)
        wal_finalize_reflected := by
          intro q s hq
          cases hq with
          | tail _ hMem =>
            exact applyWalRecord_preserves_finalized _ _ _ (hInv.wal_finalize_reflected q s hMem)
        wal_nullify_reflected := by
          intro h s hh
          cases hh with
          | tail _ hMem =>
            exact applyWalRecord_preserves_nullified _ _ _ (hInv.wal_nullify_reflected h s hMem)
        rounds_certified_in_wal := by
          intro h q hc
          simp only [applyWalRecord] at hc
          have hc' : (st.rounds h).certified = some (q, true) := by
            by_cases hEq : (h == p.view) = true <;> simpa [hEq] using hc
          exact List.Mem.tail _ (hInv.rounds_certified_in_wal h q hc')
        wal_unique_notarize := by
          intro p₁ s₁ p₂ s₂ h₁ h₂ hView
          cases h₁ with
          | head =>
            cases h₂ with
            | head => rfl
            | tail _ hMem₂ =>
              have hSome := hInv.wal_notarize_reflected p₂ s₂ hMem₂
              rw [← hView, Option.isNone_iff_eq_none.mp hNone] at hSome
              cases hSome
          | tail _ hMem₁ =>
            cases h₂ with
            | head =>
              have hSome := hInv.wal_notarize_reflected p₁ s₁ hMem₁
              rw [hView, Option.isNone_iff_eq_none.mp hNone] at hSome
              cases hSome
            | tail _ hMem₂ =>
              exact hInv.wal_unique_notarize p₁ s₁ p₂ s₂ hMem₁ hMem₂ hView
        wal_unique_finalize := by
          intro p₁ s₁ p₂ s₂ h₁ h₂ hView
          cases h₁ with
          | tail _ hMem₁ =>
            cases h₂ with
            | tail _ hMem₂ => exact hInv.wal_unique_finalize p₁ s₁ p₂ s₂ hMem₁ hMem₂ hView
        wal_nullify_finalize_mutex := by
          intro q s₁ s₂ h₁ h₂
          cases h₁ with
          | tail _ hMem₁ =>
            cases h₂ with
            | tail _ hMem₂ => exact hInv.wal_nullify_finalize_mutex q s₁ s₂ hMem₁ hMem₂
        wal_certification_recorded := by
          intro q hq
          cases hq with
          | tail _ hMem => exact hInv.wal_certification_recorded q hMem
        wal_finalize_certified := by
          intro q s hq
          cases hq with
          | tail _ hMem => exact hInv.wal_finalize_certified q s hMem
        wal_slots_lt_next := walNextSlot_gt_mem _
        wal_xmss_slot_unique := by
          intro r₁ h₁ r₂ h₂ s hs₁ hs₂
          cases h₁ with
          | head =>
            cases h₂ with
            | head => rfl
            | tail _ hMem₂ =>
              simp only [WalRecord.xmssSlot?, Option.some.injEq] at hs₁
              have hLt := hInv.wal_slots_lt_next r₂ hMem₂ s hs₂
              rw [← hs₁, hSlotEq] at hLt
              exact absurd hLt (Nat.lt_irrefl _)
          | tail _ hMem₁ =>
            cases h₂ with
            | head =>
              simp only [WalRecord.xmssSlot?, Option.some.injEq] at hs₂
              have hLt := hInv.wal_slots_lt_next r₁ hMem₁ s hs₁
              rw [← hs₂, hSlotEq] at hLt
              exact absurd hLt (Nat.lt_irrefl _)
            | tail _ hMem₂ =>
              exact hInv.wal_xmss_slot_unique r₁ hMem₁ r₂ hMem₂ s hs₁ hs₂
      }
    · exact hInv
  | doCertify p ok =>
    simp only [ReplicaState.step]
    split
    · refine {
        rounds_eq_replay := by simp [replayRounds, hInv.rounds_eq_replay]
        slot_eq_wal := by simp [walNextSlot, WalRecord.xmssSlot?, hInv.slot_eq_wal]
        emitted_in_wal := by
          intro v hv
          obtain ⟨hId, r, hrMem, hSub, hSl⟩ := hInv.emitted_in_wal v hv
          exact ⟨hId, r, List.Mem.tail _ hrMem, hSub, hSl⟩
        wal_notarize_reflected := by
          intro q s hq
          cases hq with
          | tail _ hMem =>
            exact applyWalRecord_preserves_notarized _ _ _ (hInv.wal_notarize_reflected q s hMem)
        wal_finalize_reflected := by
          intro q s hq
          cases hq with
          | tail _ hMem =>
            exact applyWalRecord_preserves_finalized _ _ _ (hInv.wal_finalize_reflected q s hMem)
        wal_nullify_reflected := by
          intro h s hh
          cases hh with
          | tail _ hMem =>
            exact applyWalRecord_preserves_nullified _ _ _ (hInv.wal_nullify_reflected h s hMem)
        rounds_certified_in_wal := by
          intro h q hc
          simp only [applyWalRecord] at hc
          by_cases hEq : (h == p.view) = true
          · simp [hEq] at hc
            obtain ⟨rfl, rfl⟩ := hc
            exact List.Mem.head _
          · simp [hEq] at hc
            exact List.Mem.tail _ (hInv.rounds_certified_in_wal h q hc)
        wal_unique_notarize := by
          intro p₁ s₁ p₂ s₂ h₁ h₂ hView
          cases h₁ with
          | tail _ hMem₁ =>
            cases h₂ with
            | tail _ hMem₂ => exact hInv.wal_unique_notarize p₁ s₁ p₂ s₂ hMem₁ hMem₂ hView
        wal_unique_finalize := by
          intro p₁ s₁ p₂ s₂ h₁ h₂ hView
          cases h₁ with
          | tail _ hMem₁ =>
            cases h₂ with
            | tail _ hMem₂ => exact hInv.wal_unique_finalize p₁ s₁ p₂ s₂ hMem₁ hMem₂ hView
        wal_nullify_finalize_mutex := by
          intro q s₁ s₂ h₁ h₂
          cases h₁ with
          | tail _ hMem₁ =>
            cases h₂ with
            | tail _ hMem₂ => exact hInv.wal_nullify_finalize_mutex q s₁ s₂ hMem₁ hMem₂
        wal_certification_recorded := by
          intro q hq
          cases hq with
          | head => simp
          | tail _ hMem =>
            cases ok <;> simp [hInv.wal_certification_recorded q hMem]
        wal_finalize_certified := by
          intro q s hq
          cases hq with
          | tail _ hMem =>
            cases ok <;> simp [hInv.wal_finalize_certified q s hMem]
        wal_slots_lt_next := walNextSlot_gt_mem _
        wal_xmss_slot_unique := by
          intro r₁ h₁ r₂ h₂ s hs₁ hs₂
          cases h₁ with
          | head => simp [WalRecord.xmssSlot?] at hs₁
          | tail _ hMem₁ =>
            cases h₂ with
            | head => simp [WalRecord.xmssSlot?] at hs₂
            | tail _ hMem₂ => exact hInv.wal_xmss_slot_unique r₁ hMem₁ r₂ hMem₂ s hs₁ hs₂
      }
    · exact hInv
  | doFinalize p =>
    simp only [ReplicaState.step]
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hCond
      obtain ⟨⟨hNotNull, hFinNone⟩, hCert⟩ := hCond
      have hSlotEq : st.nextXmssSlot = walNextSlot st.wal := hInv.slot_eq_wal
      have hMax : max (st.nextXmssSlot + 1) (walNextSlot st.wal) = st.nextXmssSlot + 1 := by
        rw [hSlotEq]
        exact Nat.max_eq_left (Nat.le_succ _)
      refine {
        rounds_eq_replay := by simp [replayRounds, hInv.rounds_eq_replay]
        slot_eq_wal := by simp [walNextSlot, WalRecord.xmssSlot?, hMax]
        emitted_in_wal := by
          intro v hv
          cases hv with
          | head =>
            exact ⟨rfl, WalRecord.finalize p st.nextXmssSlot, List.Mem.head _, rfl, rfl⟩
          | tail _ hMem =>
            obtain ⟨hId, r, hrMem, hSub, hSl⟩ := hInv.emitted_in_wal v hMem
            exact ⟨hId, r, List.Mem.tail _ hrMem, hSub, hSl⟩
        wal_notarize_reflected := by
          intro q s hq
          cases hq with
          | tail _ hMem =>
            exact applyWalRecord_preserves_notarized _ _ _ (hInv.wal_notarize_reflected q s hMem)
        wal_finalize_reflected := by
          intro q s hq
          cases hq with
          | head => simp [applyWalRecord]
          | tail _ hMem =>
            exact applyWalRecord_preserves_finalized _ _ _ (hInv.wal_finalize_reflected q s hMem)
        wal_nullify_reflected := by
          intro h s hh
          cases hh with
          | tail _ hMem =>
            exact applyWalRecord_preserves_nullified _ _ _ (hInv.wal_nullify_reflected h s hMem)
        rounds_certified_in_wal := by
          intro h q hc
          simp only [applyWalRecord] at hc
          have hc' : (st.rounds h).certified = some (q, true) := by
            by_cases hEq : (h == p.view) = true <;> simpa [hEq] using hc
          exact List.Mem.tail _ (hInv.rounds_certified_in_wal h q hc')
        wal_unique_notarize := by
          intro p₁ s₁ p₂ s₂ h₁ h₂ hView
          cases h₁ with
          | tail _ hMem₁ =>
            cases h₂ with
            | tail _ hMem₂ => exact hInv.wal_unique_notarize p₁ s₁ p₂ s₂ hMem₁ hMem₂ hView
        wal_unique_finalize := by
          intro p₁ s₁ p₂ s₂ h₁ h₂ hView
          cases h₁ with
          | head =>
            cases h₂ with
            | head => rfl
            | tail _ hMem₂ =>
              have hSome := hInv.wal_finalize_reflected p₂ s₂ hMem₂
              rw [← hView, Option.isNone_iff_eq_none.mp hFinNone] at hSome
              cases hSome
          | tail _ hMem₁ =>
            cases h₂ with
            | head =>
              have hSome := hInv.wal_finalize_reflected p₁ s₁ hMem₁
              rw [hView, Option.isNone_iff_eq_none.mp hFinNone] at hSome
              cases hSome
            | tail _ hMem₂ =>
              exact hInv.wal_unique_finalize p₁ s₁ p₂ s₂ hMem₁ hMem₂ hView
        wal_nullify_finalize_mutex := by
          intro q s₁ s₂ h₁ h₂
          cases h₁ with
          | head =>
            cases h₂ with
            | tail _ hMem₂ =>
              have hNull := hInv.wal_nullify_reflected p.view s₂ hMem₂
              rw [hNotNull] at hNull
              cases hNull
          | tail _ hMem₁ =>
            cases h₂ with
            | tail _ hMem₂ => exact hInv.wal_nullify_finalize_mutex q s₁ s₂ hMem₁ hMem₂
        wal_certification_recorded := by
          intro q hq
          cases hq with
          | tail _ hMem => exact hInv.wal_certification_recorded q hMem
        wal_finalize_certified := by
          intro q s hq
          cases hq with
          | head => exact hInv.wal_certification_recorded p (hInv.rounds_certified_in_wal p.view p hCert)
          | tail _ hMem => exact hInv.wal_finalize_certified q s hMem
        wal_slots_lt_next := walNextSlot_gt_mem _
        wal_xmss_slot_unique := by
          intro r₁ h₁ r₂ h₂ s hs₁ hs₂
          cases h₁ with
          | head =>
            cases h₂ with
            | head => rfl
            | tail _ hMem₂ =>
              simp only [WalRecord.xmssSlot?, Option.some.injEq] at hs₁
              have hLt := hInv.wal_slots_lt_next r₂ hMem₂ s hs₂
              rw [← hs₁, hSlotEq] at hLt
              exact absurd hLt (Nat.lt_irrefl _)
          | tail _ hMem₁ =>
            cases h₂ with
            | head =>
              simp only [WalRecord.xmssSlot?, Option.some.injEq] at hs₂
              have hLt := hInv.wal_slots_lt_next r₁ hMem₁ s hs₁
              rw [← hs₂, hSlotEq] at hLt
              exact absurd hLt (Nat.lt_irrefl _)
            | tail _ hMem₂ =>
              exact hInv.wal_xmss_slot_unique r₁ hMem₁ r₂ hMem₂ s hs₁ hs₂
      }
    · exact hInv
  | doNullify v =>
    simp only [ReplicaState.step]
    split
    · rename_i hCond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
      obtain ⟨hNotNull, hFinNone⟩ := hCond
      have hSlotEq : st.nextXmssSlot = walNextSlot st.wal := hInv.slot_eq_wal
      have hMax : max (st.nextXmssSlot + 1) (walNextSlot st.wal) = st.nextXmssSlot + 1 := by
        rw [hSlotEq]
        exact Nat.max_eq_left (Nat.le_succ _)
      refine {
        rounds_eq_replay := by simp [replayRounds, hInv.rounds_eq_replay]
        slot_eq_wal := by simp [walNextSlot, WalRecord.xmssSlot?, hMax]
        emitted_in_wal := by
          intro vote hv
          cases hv with
          | head =>
            exact ⟨rfl, WalRecord.nullify v st.nextXmssSlot, List.Mem.head _, rfl, rfl⟩
          | tail _ hMem =>
            obtain ⟨hId, r, hrMem, hSub, hSl⟩ := hInv.emitted_in_wal vote hMem
            exact ⟨hId, r, List.Mem.tail _ hrMem, hSub, hSl⟩
        wal_notarize_reflected := by
          intro q s hq
          cases hq with
          | tail _ hMem =>
            exact applyWalRecord_preserves_notarized _ _ _ (hInv.wal_notarize_reflected q s hMem)
        wal_finalize_reflected := by
          intro q s hq
          cases hq with
          | tail _ hMem =>
            exact applyWalRecord_preserves_finalized _ _ _ (hInv.wal_finalize_reflected q s hMem)
        wal_nullify_reflected := by
          intro h s hh
          cases hh with
          | head => simp [applyWalRecord]
          | tail _ hMem =>
            exact applyWalRecord_preserves_nullified _ _ _ (hInv.wal_nullify_reflected h s hMem)
        rounds_certified_in_wal := by
          intro h q hc
          simp only [applyWalRecord] at hc
          have hc' : (st.rounds h).certified = some (q, true) := by
            by_cases hEq : (h == v) = true <;> simpa [hEq] using hc
          exact List.Mem.tail _ (hInv.rounds_certified_in_wal h q hc')
        wal_unique_notarize := by
          intro p₁ s₁ p₂ s₂ h₁ h₂ hView
          cases h₁ with
          | tail _ hMem₁ =>
            cases h₂ with
            | tail _ hMem₂ => exact hInv.wal_unique_notarize p₁ s₁ p₂ s₂ hMem₁ hMem₂ hView
        wal_unique_finalize := by
          intro p₁ s₁ p₂ s₂ h₁ h₂ hView
          cases h₁ with
          | tail _ hMem₁ =>
            cases h₂ with
            | tail _ hMem₂ => exact hInv.wal_unique_finalize p₁ s₁ p₂ s₂ hMem₁ hMem₂ hView
        wal_nullify_finalize_mutex := by
          intro q s₁ s₂ h₁ h₂
          cases h₁ with
          | tail _ hMem₁ =>
            cases h₂ with
            | head =>
              have hSome := hInv.wal_finalize_reflected q s₁ hMem₁
              cases hOpt : (st.rounds q.view).finalized <;> simp [hOpt] at hFinNone hSome
            | tail _ hMem₂ => exact hInv.wal_nullify_finalize_mutex q s₁ s₂ hMem₁ hMem₂
        wal_certification_recorded := by
          intro q hq
          cases hq with
          | tail _ hMem => exact hInv.wal_certification_recorded q hMem
        wal_finalize_certified := by
          intro q s hq
          cases hq with
          | tail _ hMem => exact hInv.wal_finalize_certified q s hMem
        wal_slots_lt_next := walNextSlot_gt_mem _
        wal_xmss_slot_unique := by
          intro r₁ h₁ r₂ h₂ s hs₁ hs₂
          cases h₁ with
          | head =>
            cases h₂ with
            | head => rfl
            | tail _ hMem₂ =>
              simp only [WalRecord.xmssSlot?, Option.some.injEq] at hs₁
              have hLt := hInv.wal_slots_lt_next r₂ hMem₂ s hs₂
              rw [← hs₁, hSlotEq] at hLt
              exact absurd hLt (Nat.lt_irrefl _)
          | tail _ hMem₁ =>
            cases h₂ with
            | head =>
              simp only [WalRecord.xmssSlot?, Option.some.injEq] at hs₂
              have hLt := hInv.wal_slots_lt_next r₁ hMem₁ s hs₁
              rw [← hs₂, hSlotEq] at hLt
              exact absurd hLt (Nat.lt_irrefl _)
            | tail _ hMem₂ =>
              exact hInv.wal_xmss_slot_unique r₁ hMem₁ r₂ hMem₂ s hs₁ hs₂
      }
    · exact hInv

/-- Any finite trace of events (with arbitrary crashes & recoveries) preserves `ReplicaInv`. -/
theorem ReplicaInv.runTrace {st : ReplicaState} (hInv : ReplicaInv st) (evs : List ReplicaEvent) :
    ReplicaInv (st.runTrace evs) := by
  induction evs generalizing st with
  | nil => exact hInv
  | cons ev rest ih => exact ih (hInv.step ev)

/-! ### Main Crash-Safety & Stateful-XMSS Theorems -/

/-- Theorem (Crash-Safe No-Equivocation: `NullifyFinalize`):
    Across any trace with arbitrary crashes and recoveries, an honest replica never emits
    both `Finalize(p)` and `Nullify(p.view)`. -/
theorem crash_safe_no_nullify_finalize (id : ValidatorId) (evs : List ReplicaEvent)
    (p : Proposal) (s₁ s₂ : XmssSlot)
    (hFin : ({ signer := id, subject := .finalize p, slot := s₁ } : SignedVote) ∈
      ((ReplicaState.init id).runTrace evs).emitted)
    (hNull : ({ signer := id, subject := .nullify p.view, slot := s₂ } : SignedVote) ∈
      ((ReplicaState.init id).runTrace evs).emitted) :
    False := by
  have hInv := (ReplicaInv.init id).runTrace evs
  obtain ⟨_, r₁, hr₁, hSub₁, _⟩ := hInv.emitted_in_wal _ hFin
  obtain ⟨_, r₂, hr₂, hSub₂, _⟩ := hInv.emitted_in_wal _ hNull
  cases r₁ <;> simp [WalRecord.subject?] at hSub₁
  cases r₂ <;> simp [WalRecord.subject?] at hSub₂
  subst hSub₁; subst hSub₂
  exact hInv.wal_nullify_finalize_mutex _ _ _ hr₁ hr₂

/-- Theorem (Crash-Safe No-Equivocation: `ConflictingNotarize`):
    Across any trace with arbitrary crashes and recoveries, an honest replica never emits
    two distinct `Notarize` votes in the same view. -/
theorem crash_safe_unique_notarize (id : ValidatorId) (evs : List ReplicaEvent)
    (p₁ p₂ : Proposal) (s₁ s₂ : XmssSlot)
    (h₁ : ({ signer := id, subject := .notarize p₁, slot := s₁ } : SignedVote) ∈
      ((ReplicaState.init id).runTrace evs).emitted)
    (h₂ : ({ signer := id, subject := .notarize p₂, slot := s₂ } : SignedVote) ∈
      ((ReplicaState.init id).runTrace evs).emitted)
    (hView : p₁.view = p₂.view) :
    p₁ = p₂ := by
  have hInv := (ReplicaInv.init id).runTrace evs
  obtain ⟨_, r₁, hr₁, hSub₁, _⟩ := hInv.emitted_in_wal _ h₁
  obtain ⟨_, r₂, hr₂, hSub₂, _⟩ := hInv.emitted_in_wal _ h₂
  cases r₁ <;> simp [WalRecord.subject?] at hSub₁
  cases r₂ <;> simp [WalRecord.subject?] at hSub₂
  subst hSub₁; subst hSub₂
  exact hInv.wal_unique_notarize _ _ _ _ hr₁ hr₂ hView

/-- Theorem (Stateful-XMSS One-Time-Slot Safety):
    Across any trace with arbitrary crashes and recoveries, an honest replica NEVER reuses
    an XMSS signing slot for two different votes (`v₁.slot = v₂.slot → v₁ = v₂`). -/
theorem crash_safe_xmss_slot_unique (id : ValidatorId) (evs : List ReplicaEvent)
    (v₁ v₂ : SignedVote)
    (h₁ : v₁ ∈ ((ReplicaState.init id).runTrace evs).emitted)
    (h₂ : v₂ ∈ ((ReplicaState.init id).runTrace evs).emitted)
    (hSlot : v₁.slot = v₂.slot) :
    v₁ = v₂ := by
  have hInv := (ReplicaInv.init id).runTrace evs
  obtain ⟨hId₁, r₁, hr₁, hSub₁, hSl₁⟩ := hInv.emitted_in_wal v₁ h₁
  obtain ⟨hId₂, r₂, hr₂, hSub₂, hSl₂⟩ := hInv.emitted_in_wal v₂ h₂
  rw [← hSlot] at hSl₂
  have hrEq : r₁ = r₂ := hInv.wal_xmss_slot_unique r₁ hr₁ r₂ hr₂ v₁.slot hSl₁ hSl₂
  subst hrEq
  rw [hSub₁] at hSub₂
  have hSubEq : v₁.subject = v₂.subject := Option.some.inj hSub₂
  cases v₁; cases v₂
  simp only at hId₁ hId₂ hSubEq hSlot
  subst hId₁; subst hId₂; subst hSubEq; subst hSlot
  rfl

end LeanSimplex
