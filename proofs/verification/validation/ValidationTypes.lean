import Std

namespace Ghost.Validation

inductive Field where
  | coinTreeRoot | dataTreeRoot | dataMarkerRoot
  | coinLookupRoot | dataLookupRoot | coinMarkerRoot | lookupDigest
  deriving DecidableEq

inductive Fault where
  | known | uncles | uncleHash | txHash
  | missingWithdrawals | withdrawalsHash | extraWithdrawals
  | sidecar (index : Nat) | blobGas | unexpectedBlobs
  | unknownAncestor | prunedAncestor
  | gas | bloom | receipts | policy | treeRead
  | missing (field : Field) | mismatch (field : Field) | unexpected
  | stateRoot
  deriving DecidableEq

-- A pair records the header value and the independent computed value. Only
-- equality is observed, so natural labels also suffice for hashes and blooms.
abbrev Values := Nat × Nat

structure Tx where
  blobs : Nat
  sidecar : Bool

structure Body where
  known : Bool
  engineReject : Bool
  uncleHash : Values
  txHash : Values
  withdrawalsHash : Option Nat
  withdrawalRoot : Option Nat
  txs : List Tx
  blobGas : Option Nat
  parentState : Bool
  parentBlock : Bool

structure Roots where
  remote : Field → Option Nat
  actual : Field → Nat
  readError : Bool

structure Post where
  gas : Values
  bloom : Values
  receipts : Values
  policy : Bool
  roots : Roots
  stateRoot : Values

def first : List (Option Fault) → Option Fault
  | [] => none
  | none :: rest => first rest
  | some fault :: _ => some fault

def issue (bad : Bool) (fault : Fault) : Option Fault := if bad then some fault else none

def compareValues (v : Values) (fault : Fault) := issue (v.1 != v.2) fault

def withdrawals (b : Body) : Option Fault :=
  match b.withdrawalsHash, b.withdrawalRoot with
  | some _, none => some .missingWithdrawals
  | some h, some w => compareValues (h, w) .withdrawalsHash
  | none, some _ => some .extraWithdrawals
  | none, none => none

def firstSidecar : Nat → List Tx → Option Fault
  | _, [] => none
  | i, t :: ts => if t.sidecar then some (.sidecar i) else firstSidecar (i + 1) ts

def blobCount (ts : List Tx) := (ts.map Tx.blobs).sum

-- The projected node has 64-bit int. Go addition wraps modulo 2^64.
-- The non-nil gas path converts to uint64, the nil path compares signed int.
def countWord (ts : List Tx) := blobCount ts % 2^64

def blobCheck (unit : Nat) (b : Body) : Option Fault :=
  match b.blobGas with
  | some gas => issue (countWord b.txs != gas / unit) .blobGas
  | none => issue (decide (0 < countWord b.txs ∧ countWord b.txs < 2^63)) .unexpectedBlobs

def ancestor (b : Body) : Option Fault :=
  if b.parentState then none
  else if b.parentBlock then some .prunedAncestor else some .unknownAncestor

abbrev Fields := List (Field × Bool)

def carries (fields : Fields) (r : Roots) :=
  fields.any fun f => (r.remote f.1).isSome

def hasLookups (fields : Fields) (r : Roots) :=
  fields.any fun f => f.2 && (r.remote f.1).isSome

def checkField (r : Roots) (lookups : Bool) (f : Field × Bool) : Option Fault :=
  if f.2 && !lookups then none else
  match r.remote f.1 with
  | none => some (.missing f.1)
  | some h => compareValues (h, r.actual f.1) (.mismatch f.1)

def treeChecks (fields : Fields) (r : Roots) : List (Option Fault) :=
  if carries fields r then
    issue r.readError .treeRead :: fields.map (checkField r (hasLookups fields r))
  else []

def checkPresence (london : Bool) (r : Roots) (f : Field) : Option Fault :=
  issue ((r.remote f).isSome != london) (if london then .missing f else .unexpected)

end Ghost.Validation
