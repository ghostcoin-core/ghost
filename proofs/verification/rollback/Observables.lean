import RollbackTrace

namespace Ghost.Rollback

-- Single-account StateDB experiment. Dirty map size is either zero or one
-- because no other address is used here. Logs use two transaction hashes.
structure Observation where
  rejected : Bool
  next : Nat
  revisions : List Revision
  entries : Nat
  dirtyCount : Int
  dirtyKeys : Nat
  present : Bool
  destroyed : Bool
  balance : Nat
  nonce : Nat
  code : Nat
  storage : Nat
  transient : Nat
  refund : Nat
  preimage : Option Nat
  addressWarm : Bool
  slotWarm : Bool
  logSize : Nat
  logs1 : List (Nat × Nat)
  logs2 : List (Nat × Nat)
  deriving DecidableEq

def observe (s : Database) (rejected : Bool) : Observation :=
  let v := s.journal.ledger.view
  let a := (v.objects 3).getD {}
  let d := s.journal.ledger.dirties 3
  ⟨rejected, s.nextRevisionId, s.validRevisions, s.journal.entries.length,
    d, if d == 0 then 0 else 1, (v.objects 3).isSome, a.destroyed, a.balance,
    a.nonce, a.code, a.storage 5, v.transient (3, 5), v.refund, v.preimages 5,
    v.warm 3, v.slots (3, 5), v.logSize, v.logs 1, v.logs 2⟩

-- Expected panics occupy single-command rows. The Go test catches just the
-- invalid revision panic and continues on the unchanged database.
def replay (s : Database) : List (List Action × Observation) → Bool
  | [] => true
  | (xs, expected) :: rows =>
    match run step s xs with
    | some t => decide (observe t false = expected) && replay t rows
    | none => xs.length == 1 && decide (observe s true = expected) && replay s rows

-- Separate real-commit projection. Addresses here label the sender, totals,
-- coin tree and data tree. Log payloads are represented by their byte length.
structure Funding where
  sender : Nat
  totalIn : Nat
  totalOut : Nat
  coins : Nat
  data : Nat
  logSize : Nat
  logs : List (Nat × Nat)
  next : Nat
  live : List Nat
  deriving DecidableEq

def funding (s : Database) : Funding :=
  let v := s.journal.ledger.view
  let acct := fun a => (v.objects a).getD {}
  ⟨(acct 1).balance, (acct 2).storage 0, (acct 2).storage 1, (acct 3).storage 1,
    (acct 4).storage 1, v.logSize, v.logs 1, s.nextRevisionId, s.validRevisions.map Revision.id⟩

def original : Nat := 1000000000000000000
def coin : Nat := 37
def reserve : Nat := 250000000000000000
def burned := coin + reserve

def initial : List Action :=
  [.edit (.create 1), .edit (.balance 1 original), .edit (.nonce 1 1), .edit (.log 1 1)]

-- Outer save, then the coin commit's internal save.
def coinCommit : List Action :=
  [.save, .save, .edit (.create 3), .edit (.nonce 3 1), .edit (.storage 3 1 1),
   .edit (.create 2), .edit (.nonce 2 1), .edit (.storage 2 0 coin),
   .edit (.log 1 (8 + 32 + 32 + 380 + 16)), .edit (.balance 1 (original - coin))]

def dataCommit : List Action :=
  [.save, .edit (.create 4), .edit (.nonce 4 1), .edit (.storage 4 1 1),
   .edit (.storage 2 0 burned), .edit (.balance 1 (original - burned)),
   .edit (.log 1 (8 + 32 + 380 + 16))]

def fundingBatches :=
  [initial, coinCommit, .save :: dataCommit, [.restore 2], dataCommit, [.restore 0]]

def runFunding (s : Database) : List (List Action) → Option (List Funding)
  | [] => some []
  | xs :: rest => do
    let t ← run step s xs
    let tail ← runFunding t rest
    return funding t :: tail

end Ghost.Rollback
