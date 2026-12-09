import LeanSimplex.Types
import LeanSimplex.WalRecovery
import LeanSimplex.Optimizations
import LeanSimplex.Pipeline

namespace LeanSimplex.Oracle

/-- Format a `SignedVote` as compact JSON for differential testing against Rust simulators. -/
def voteToJson (v : SignedVote) : String :=
  match v.subject with
  | .notarize p =>
    "{\"kind\":\"notarize\",\"signer\":" ++ toString v.signer ++
    ",\"view\":" ++ toString p.view ++
    ",\"parent_view\":" ++ toString p.parentView ++
    ",\"parent_digest\":" ++ toString p.parentDigest ++
    ",\"digest\":" ++ toString p.digest ++
    ",\"slot\":" ++ toString v.slot ++ "}"
  | .finalize p =>
    "{\"kind\":\"finalize\",\"signer\":" ++ toString v.signer ++
    ",\"view\":" ++ toString p.view ++
    ",\"parent_view\":" ++ toString p.parentView ++
    ",\"parent_digest\":" ++ toString p.parentDigest ++
    ",\"digest\":" ++ toString p.digest ++
    ",\"slot\":" ++ toString v.slot ++ "}"
  | .nullify h =>
    "{\"kind\":\"nullify\",\"signer\":" ++ toString v.signer ++
    ",\"view\":" ++ toString h ++
    ",\"slot\":" ++ toString v.slot ++ "}"

/-- Extended oracle session state tracking `OptFlags`, `epoch`, and `fsync` count alongside `ReplicaState`. -/
structure OracleSession where
  replica     : ReplicaState
  flags       : OptFlags := {}
  epoch       : Nat := 0
  fsyncs      : Nat := 0
  pipeline    : DepthKPipeline Unit := { committed := () }
  committee   : List Validator := []
  batch       : List SignedVote := []
  finalizedView : View := 0

/-- Format a single step result as a JSON line. -/
def stepResultJson (prev next : OracleSession) : String :=
  let emittedJson :=
    if next.replica.emitted.length > prev.replica.emitted.length then
      match next.replica.emitted with
      | v :: _ => voteToJson v
      | [] => "null"
    else
      "null"
  "{\"emitted\":" ++ emittedJson ++
  ",\"next_xmss_slot\":" ++ toString next.replica.nextXmssSlot ++
  ",\"wal_len\":" ++ toString next.replica.wal.length ++
  ",\"total_emitted\":" ++ toString next.replica.emitted.length ++
  ",\"fsyncs\":" ++ toString next.fsyncs ++
  ",\"speculative\":" ++ toString (!next.pipeline.inflight.isEmpty) ++
  ",\"speculative_depth\":" ++ toString next.pipeline.inflight.length ++ "}"

/-- Parse a whitespace-delimited command line into a `ReplicaEvent`, `init`, or `flags`. -/
inductive OracleCmd where
  | init (id : ValidatorId)
  | setFlags (f : OptFlags)
  | setEpoch (e : Nat)
  | setCommittee (validators : List Validator)
  | verifiedVote (vote : SignedVote)
  | event (ev : ReplicaEvent)
  | noop
  deriving Repr

def parseBool? : String → Option Bool
  | "true" | "1"  => some true
  | "false" | "0" => some false
  | _             => none

private def parseProposal? (view parentView parentDigest digest : String) : Option Proposal := do
  return ⟨← view.toNat?, ← parentView.toNat?, ← parentDigest.toNat?, ← digest.toNat?⟩

private def parseCommittee (seen : List ValidatorId) : List String → Option (List Validator)
  | [] => some []
  | idStr :: stakeStr :: rest => do
    let id ← idStr.toNat?
    let stake ← stakeStr.toNat?
    if stake == 0 || seen.contains id then none
    else return ⟨id, stake⟩ :: (← parseCommittee (id :: seen) rest)
  | _ => none

private def parseSubject? : List String → Option Subject
  | ["notarize", v, pv, pd, d] => (parseProposal? v pv pd d).map Subject.notarize
  | ["finalize", v, pv, pd, d] => (parseProposal? v pv pd d).map Subject.finalize
  | ["nullify", v] => v.toNat?.map Subject.nullify
  | _ => none

def parseLine (line : String) : Except String OracleCmd := do
  let cleaned := (line.replace "\r" "").replace "\n" ""
  let toks := cleaned.splitOn " " |>.filter (fun s => !s.isEmpty)
  match toks with
  | [] => pure .noop
  | ["init", idStr] =>
    match idStr.toNat? with
    | some id => pure (.init id)
    | none => throw s!"invalid validator id: {idStr}"
  | ["epoch", eStr] =>
    match eStr.toNat? with
    | some e => pure (.setEpoch e)
    | none => throw s!"invalid epoch: {eStr}"
  | "committee" :: entries =>
    match parseCommittee [] entries with
    | some (v :: vs) => pure (.setCommittee (v :: vs))
    | _ => throw "committee requires distinct validator IDs and positive stake"
  | "verified_vote" :: idStr :: fields =>
    match idStr.toNat?, parseSubject? fields with
    | some id, some subject => pure (.verifiedVote { signer := id, subject := subject, slot := 0 })
    | _, _ => throw s!"invalid verified_vote args: {line}"
  | ["flags", mw, fp, pc, bp] =>
    match parseBool? mw, parseBool? fp, parseBool? pc, parseBool? bp with
    | some b1, some b2, some b3, some b4 =>
      pure (.setFlags {
        minimalWalFsync := b1
        fastPathFinalization := b2
        pipelinedCertify := b3
        batcherSkipPruning := b4
      })
    | _, _, _, _ => throw s!"invalid flags args: {line}"
  | ["notarize", vStr, pvStr, pdStr, dStr] =>
    match parseProposal? vStr pvStr pdStr dStr with
    | some p => pure (.event (.doNotarize p))
    | none => throw s!"invalid notarize args: {line}"
  | ["certify", vStr, pvStr, pdStr, dStr, okStr] =>
    match parseProposal? vStr pvStr pdStr dStr, parseBool? okStr with
    | some p, some ok => pure (.event (.doCertify p ok))
    | _, _ => throw s!"invalid certify args: {line}"
  | ["finalize", vStr, pvStr, pdStr, dStr] =>
    match parseProposal? vStr pvStr pdStr dStr with
    | some p => pure (.event (.doFinalize p))
    | none => throw s!"invalid finalize args: {line}"
  | ["nullify", vStr] =>
    match vStr.toNat? with
    | some v => pure (.event (.doNullify v))
    | none => throw s!"invalid nullify view: {vStr}"
  | ["crash"] =>
    pure (.event .crashAndRecover)
  | _ =>
    throw s!"unknown command: {line}"

private def commitSpeculation (st : DepthKPipeline Unit) (p : Proposal) : DepthKPipeline Unit :=
  if p.view ≤ st.committedView then st
  else
    let remaining :=
      match st.inflight.dropWhile (fun (pending, _) => decide (pending.view < p.view)) with
      | (pending, _) :: rest => if pending == p then rest else []
      | [] => []
    { st with committedView := p.view, committedDigest := p.digest, inflight := remaining }

def stepSession (sess : OracleSession) (ev : ReplicaEvent) : OracleSession :=
  let actualEvent :=
    if ev == .crashAndRecover && sess.flags.minimalWalFsync then .crashAndRecoverMinimal else ev
  let nextReplica := sess.replica.step actualEvent
  let emittedNew := nextReplica.emitted.length > sess.replica.emitted.length
  let fsyncDelta :=
    match ev with
    | .crashAndRecover | .crashAndRecoverMinimal => 0
    | .doCertify _ _ =>
      if !sess.flags.minimalWalFsync && nextReplica.wal.length > sess.replica.wal.length then 1 else 0
    | _ => if emittedNew then 1 else 0
  let pipeline := sess.pipeline
  let nextPipeline :=
    match ev with
    | .doNotarize p =>
      if emittedNew && sess.flags.pipelinedCertify then pipeline.pushNotarized (fun _ _ => ()) p
      else pipeline
    | .doFinalize p => if emittedNew then commitSpeculation pipeline p else pipeline
    | .doNullify v => if emittedNew then pipeline.rollbackFrom v else pipeline
    | .crashAndRecover | .crashAndRecoverMinimal => { pipeline with inflight := [] }
    | .doCertify _ _ => pipeline
  { sess with
    replica := nextReplica
    fsyncs := sess.fsyncs + fsyncDelta
    pipeline := nextPipeline }

theorem stepSession_preserves_replica_inv (sess : OracleSession) (ev : ReplicaEvent)
    (hInv : ReplicaInv sess.replica) : ReplicaInv (stepSession sess ev).replica :=
  hInv.step _

/-- Keep the batcher on or above the highest view with an observed finalization. -/
private def pruneBatch (sess : OracleSession) : OracleSession :=
  if sess.flags.batcherSkipPruning then
    { sess with batch := pruneBefore sess.finalizedView sess.batch }
  else sess

private structure BatchResult where
  ignored : Bool := false
  quorum : Bool := false
  fastFinalized : Bool := false
  fastNullified : Bool := false

private def batchResultJson (sess : OracleSession) (result : BatchResult) : String :=
  "{\"ignored\":" ++ toString result.ignored ++
  ",\"quorum\":" ++ toString result.quorum ++
  ",\"fast_finalized\":" ++ toString result.fastFinalized ++
  ",\"fast_nullified\":" ++ toString result.fastNullified ++
  ",\"finalized_view\":" ++ toString sess.finalizedView ++
  ",\"buffered_votes\":" ++ toString sess.batch.length ++ "}"

/-- The oracle accepts already verified votes as inputs. Stake is counted once per signer. -/
private def observeVote (sess : OracleSession) (vote : SignedVote) : OracleSession × BatchResult := Id.run do
  let ignored := !sess.committee.any (fun v => v.id == vote.signer) ||
    (sess.flags.batcherSkipPruning && vote.subject.view < sess.finalizedView)
  if ignored then return (sess, { ignored := true })
  let batch := if sess.batch.contains vote then sess.batch else vote :: sess.batch
  let signers := validSignersFor (fun _ => true) vote.subject batch
  let quorum := @decide (IsQuorum sess.committee signers) (by unfold IsQuorum; infer_instance)
  let fast := sess.flags.fastPathFinalization
  let fastFinalized := match vote.subject with
    | .notarize _ =>
      fast && @decide (IsFastQuorum sess.committee signers) (by unfold IsFastQuorum; infer_instance)
    | _ => false
  let fastNullified := match vote.subject with
    | .nullify _ =>
      fast && @decide (IsFastNullQuorum sess.committee signers) (by unfold IsFastNullQuorum; infer_instance)
    | _ => false
  let finalized := match vote.subject with
    | .finalize _ => quorum
    | _ => fastFinalized
  let next := { sess with batch }
  let next :=
    if finalized && sess.finalizedView < vote.subject.view then
      pruneBatch { next with finalizedView := vote.subject.view }
    else next
  return (next, { quorum, fastFinalized, fastNullified })

private def checkOracleOptimizations (p₁ p₂ : Proposal) : Except String Unit := do
  let baseline : OracleSession := { replica := ReplicaState.init 7 }
  let certified := stepSession baseline (.doCertify p₁ true)
  let duplicate := stepSession certified (.doCertify p₁ false)
  unless certified.fsyncs == 1 && duplicate.fsyncs == 1 && duplicate.replica.wal.length == 1 do
    throw "duplicate certification changed the WAL or fsync count"

  let minimal := { baseline with flags := { minimalWalFsync := true } }
  let finalized := stepSession (stepSession minimal (.doCertify p₁ true)) (.doFinalize p₁)
  let volatile := stepSession finalized (.doCertify p₂ true)
  let recovered := stepSession volatile .crashAndRecover
  let rejected := stepSession recovered (.doFinalize p₂)
  unless recovered.replica.wal == [.finalize p₁ 0] && recovered.replica.nextXmssSlot == 1 &&
      recovered.replica.certifiedHistory.contains p₁ && recovered.fsyncs == 1 &&
      rejected.replica.emitted.length == 1 do
    throw "minimal-WAL recovery lost signing evidence or retained a volatile voting guard"

  let pipelined := { baseline with flags := { pipelinedCertify := true } }
  let head := stepSession pipelined (.doNotarize p₁)
  let unrelated := stepSession head (.doNotarize { p₂ with parentDigest := p₁.digest + 1 })
  let tail := stepSession head (.doNotarize p₂)
  let prefixCommitted := stepSession (stepSession tail (.doCertify p₁ true)) (.doFinalize p₁)
  let rolledBack := stepSession prefixCommitted (.doNullify p₂.view)
  unless unrelated.pipeline.inflight == [(p₁, ())] &&
      prefixCommitted.pipeline.inflight == [(p₂, ())] &&
      rolledBack.pipeline.inflight.isEmpty && rolledBack.pipeline.committedDigest == p₁.digest do
    throw "speculation accepted an unrelated parent or discarded the wrong proposals"

  let batching := { baseline with committee := [⟨1, 4⟩, ⟨2, 1⟩] }
  let optimized := { batching with flags := { fastPathFinalization := true, batcherSkipPruning := true } }
  let oldVote : SignedVote := ⟨1, .notarize p₁, 0⟩
  let vote : SignedVote := ⟨1, .notarize p₂, 0⟩
  let lastVote := { vote with signer := 2 }
  let (buffered, _) := observeVote optimized oldVote
  let (belowThreshold, first) := observeVote buffered vote
  let (pruned, last) := observeVote belowThreshold lastVote
  let (afterOldVote, stale) := observeVote pruned oldVote
  let (normal, _) := observeVote batching vote
  let (_, noFastPath) := observeVote normal lastVote
  unless first.quorum && !first.fastFinalized && last.fastFinalized &&
      pruned.finalizedView == p₂.view && afterOldVote.batch.length == 2 &&
      stale.ignored && noFastPath.quorum && !noFastPath.fastFinalized do
    throw "fast quorum threshold or historical pruning behaved incorrectly"

/-- Built-in adversarial self-test exercising notarize, crash, conflicting notarize,
    certify, finalize, crash, and attempted nullify-after-finalize. -/
def runSelfTest : IO UInt32 := do
  let p1 : Proposal := { view := 1, parentView := 0, parentDigest := 0, digest := 111 }
  let p1Conflict : Proposal := { view := 1, parentView := 0, parentDigest := 0, digest := 999 }
  let p2 : Proposal := { view := 2, parentView := 1, parentDigest := 111, digest := 222 }
  let trace : List ReplicaEvent := [
    .doNotarize p1,         -- emits notarize(p1) at slot 0
    .crashAndRecover,       -- wipes volatile state, replays WAL
    .doNotarize p1Conflict, -- MUST be rejected (no ConflictingNotarize)
    .doFinalize p1,         -- MUST be rejected (not yet certified)
    .doCertify p1 true,     -- persists certify(p1, true)
    .crashAndRecover,       -- crash after certify, before finalize
    .doFinalize p1,         -- emits finalize(p1) at slot 1
    .crashAndRecover,       -- crash after finalize
    .doNullify 1,           -- MUST be rejected (no NullifyFinalize)
    .doNullify 2,           -- emits nullify(2) at slot 2
    .doCertify p2 true,
    .doFinalize p2          -- MUST be rejected (view 2 already nullified)
  ]
  let finalSt := (ReplicaState.init 7).runTrace trace
  if finalSt.emitted.length != 3 || finalSt.nextXmssSlot != 3 then
    IO.eprintln s!"self-test failed: emitted={finalSt.emitted.length}, slot={finalSt.nextXmssSlot}"
    return 1
  if let .error err := checkOracleOptimizations p1 p2 then
    IO.eprintln s!"self-test failed: {err}"
    return 1
  IO.println s!"lean-simplex-oracle self-test OK (emitted={finalSt.emitted.length}, next_xmss_slot={finalSt.nextXmssSlot})"
  return 0

partial def repl (stdin : IO.FS.Stream) (sess : OracleSession) : IO UInt32 := do
  let line ← stdin.getLine
  if line.isEmpty then
    return 0
  match parseLine line with
  | .error msg =>
    IO.eprintln s!"error: {msg}"
    return 1
  | .ok .noop =>
    repl stdin sess
  | .ok (.init id) =>
    let fresh : OracleSession := { replica := ReplicaState.init id, flags := sess.flags }
    let stdout ← IO.getStdout
    stdout.putStrLn ("{\"init\":" ++ toString id ++ ",\"next_xmss_slot\":0}")
    stdout.flush
    repl stdin fresh
  | .ok (.setFlags f) =>
    let pipeline := if f.pipelinedCertify then sess.pipeline else { sess.pipeline with inflight := [] }
    let updated := pruneBatch { sess with flags := f, pipeline }
    let stdout ← IO.getStdout
    stdout.putStrLn ("{\"flags_set\":true,\"minimal_wal_fsync\":" ++ toString f.minimalWalFsync ++
      ",\"fast_path_finalization\":" ++ toString f.fastPathFinalization ++
      ",\"pipelined_certify\":" ++ toString f.pipelinedCertify ++
      ",\"batcher_skip_pruning\":" ++ toString f.batcherSkipPruning ++ "}")
    stdout.flush
    repl stdin updated
  | .ok (.setEpoch e) =>
    let nextEpoch := if e >= sess.epoch then e else sess.epoch
    let updated := { sess with epoch := nextEpoch }
    let stdout ← IO.getStdout
    stdout.putStrLn ("{\"epoch\":" ++ toString updated.epoch ++
      ",\"next_xmss_slot\":" ++ toString updated.replica.nextXmssSlot ++ "}")
    stdout.flush
    repl stdin updated
  | .ok (.setCommittee validators) =>
    let stdout ← IO.getStdout
    stdout.putStrLn ("{\"committee_size\":" ++ toString validators.length ++ "}")
    stdout.flush
    repl stdin { sess with committee := validators, batch := [] }
  | .ok (.verifiedVote vote) =>
    let (next, result) := observeVote sess vote
    let stdout ← IO.getStdout
    stdout.putStrLn (batchResultJson next result)
    stdout.flush
    repl stdin next
  | .ok (.event ev) =>
    let next := stepSession sess ev
    let stdout ← IO.getStdout
    stdout.putStrLn (stepResultJson sess next)
    stdout.flush
    repl stdin next

end LeanSimplex.Oracle

def main (args : List String) : IO UInt32 := do
  if args.contains "--self-test" then
    LeanSimplex.Oracle.runSelfTest
  else
    let stdin ← IO.getStdin
    LeanSimplex.Oracle.repl stdin { replica := LeanSimplex.ReplicaState.init 0 }
