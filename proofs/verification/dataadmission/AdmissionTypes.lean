import VisitOpenings
import EncodingResult

namespace Ghost.DataAdmission
open RevealEncoding

-- These are public fields and supplied decisions. No key or witness
-- construction is needed to decide whether the client reaches the prover.
structure Snapshot where
  now : Chain
  recordTip : Tip
  spent : Bool
  chainId : Bytes
  genesis : Bytes
  root : Bytes
  marker : Bytes
  fingerprint : Bytes
  owns : Bool

structure Parameters where
  chainId : Bytes
  version : Bytes
  domain : Bytes
  deriving DecidableEq

structure Terms where
  purpose : Purpose
  party : Bytes
  fee : Amount

structure Request where
  purpose : Purpose
  root : Bytes
  party : Bytes
  fee : Bytes
  rule : Bytes
  deriving DecidableEq

structure Question where
  valid : Bool
  params : Parameters
  root : Bytes
  fingerprint : Bytes
  markerRoot : Bytes
  observedRoot : Option Bytes

inductive Error where
  | wrongTip | spent | fee | wrongKey | feeHeader | feeRange | feeWindow | feeCover
  | invalidContext | recordMismatch
  deriving DecidableEq

inductive Call where
  | owner | price (amount : Bytes) | domain | context | witness
  deriving DecidableEq

structure Gate where
  call : Option Call
  reason : Option Error

structure Verdict where
  reason : Option Error
  calls : List Call
  deriving DecidableEq

def run : List Gate → Verdict
  | [] => ⟨none,[]⟩
  | g::rest =>
    match g.reason with
    | some err => ⟨some err,g.call.toList⟩
    | none =>
      let next := run rest
      ⟨next.reason,g.call.toList ++ next.calls⟩

def reject (bad : Bool) (err : Error) : Option Error := if bad then some err else none

def status (s : Snapshot) : Gate :=
  ⟨none,if s.now.tip ≠ s.recordTip then some .wrongTip else reject s.spent .spent⟩

def feeError : Except QuoteFault Amount → Option Error
  | .ok _ => none
  | .error .amount => some .fee
  | .error .header => some .feeHeader
  | .error .range => some .feeRange
  | .error .window => some .feeWindow
  | .error .cover => some .feeCover

end Ghost.DataAdmission
