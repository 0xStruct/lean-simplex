import LeanSimplex.Types
import LeanSimplex.WalRecovery
import LeanSimplex.Optimizations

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
  speculative : Option Proposal := none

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
  ",\"speculative\":" ++ (if next.speculative.isSome then "true" else "false") ++ "}"

/-- Parse a whitespace-delimited command line into a `ReplicaEvent`, `init`, or `flags`. -/
inductive OracleCmd where
  | init (id : ValidatorId)
  | setFlags (f : OptFlags)
  | setEpoch (e : Nat)
  | event (ev : ReplicaEvent)
  | noop
  deriving Repr

def parseBool? : String → Option Bool
  | "true" | "1"  => some true
  | "false" | "0" => some false
  | _             => none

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
    match vStr.toNat?, pvStr.toNat?, pdStr.toNat?, dStr.toNat? with
    | some v, some pv, some pd, some d =>
      pure (.event (.doNotarize { view := v, parentView := pv, parentDigest := pd, digest := d }))
    | _, _, _, _ => throw s!"invalid notarize args: {line}"
  | ["certify", vStr, pvStr, pdStr, dStr, okStr] =>
    match vStr.toNat?, pvStr.toNat?, pdStr.toNat?, dStr.toNat?, parseBool? okStr with
    | some v, some pv, some pd, some d, some ok =>
      pure (.event (.doCertify { view := v, parentView := pv, parentDigest := pd, digest := d } ok))
    | _, _, _, _, _ => throw s!"invalid certify args: {line}"
  | ["finalize", vStr, pvStr, pdStr, dStr] =>
    match vStr.toNat?, pvStr.toNat?, pdStr.toNat?, dStr.toNat? with
    | some v, some pv, some pd, some d =>
      pure (.event (.doFinalize { view := v, parentView := pv, parentDigest := pd, digest := d }))
    | _, _, _, _ => throw s!"invalid finalize args: {line}"
  | ["nullify", vStr] =>
    match vStr.toNat? with
    | some v => pure (.event (.doNullify v))
    | none => throw s!"invalid nullify view: {vStr}"
  | ["crash"] =>
    pure (.event .crashAndRecover)
  | _ =>
    throw s!"unknown command: {line}"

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
  IO.println s!"lean-simplex-oracle self-test OK (emitted={finalSt.emitted.length}, next_xmss_slot={finalSt.nextXmssSlot})"
  return 0

def stepSession (sess : OracleSession) (ev : ReplicaEvent) : OracleSession :=
  let nextReplica :=
    match ev with
    | .crashAndRecover =>
      if sess.flags.minimalWalFsync then
        let stripped := stripNonSigningWal sess.replica.wal
        { sess.replica with
          wal := stripped
          rounds := replayRounds stripped
          nextXmssSlot := walNextSlot stripped }
      else
        sess.replica.recover
    | _ => sess.replica.step ev
  let emittedNew := nextReplica.emitted.length > sess.replica.emitted.length
  let fsyncDelta :=
    match ev with
    | .crashAndRecover => 0
    | .doCertify _ _ => if sess.flags.minimalWalFsync then 0 else 1
    | _ => if emittedNew then 1 else 0
  let nextSpec :=
    if !sess.flags.pipelinedCertify then none
    else match ev with
    | .doNotarize p => if emittedNew then some p else sess.speculative
    | .doFinalize _ => if emittedNew then none else sess.speculative
    | .doNullify _  => if emittedNew then none else sess.speculative
    | .crashAndRecover => none
    | .doCertify _ _ => sess.speculative
  { sess with
    replica := nextReplica
    fsyncs := sess.fsyncs + fsyncDelta
    speculative := nextSpec }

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
    let updated := { sess with flags := f }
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
