import ImportBatch

namespace Ghost.Import

inductive Fixture where
  | valid | header | uncles | tx | processor | gas | bloom | receipts
  | coin | data | dataMarker | coinLookup | dataLookup | coinMarker | digest | root
  deriving DecidableEq

structure Observation where
  ok : Bool
  index : Option Nat
  bodies : Nat
  executions : Nat
  finalized : Nat
  states : Nat
  storedMask : Nat
  height : Nat
  deriving DecidableEq

structure Row where
  fixture : Fixture
  atBlock : Nat
  head : Bool
  result : Observation

def ofField : Validation.Field → Fixture
  | .coinTreeRoot => .coin
  | .dataTreeRoot => .data
  | .dataMarkerRoot => .dataMarker
  | .coinLookupRoot => .coinLookup
  | .dataLookupRoot => .dataLookup
  | .coinMarkerRoot => .coinMarker
  | .lookupDigest => .digest

-- Zero and one distinguish equal and unequal labelled digests. The public
-- chain fixture uses the stated header outcome and no finalization reward.
def sample (f : Fixture) (head : Bool) : Candidate where
  items := if f = .processor then [⟨⟨0, false⟩, {kind := 0}⟩] else []
  settings := {}
  headerOK := f != .header
  london := true
  engineReject := false
  uncleHash := (if f = .uncles then 1 else 0, 0)
  txHash := (if f = .tx then 1 else 0, 0)
  withdrawalsHash := none
  withdrawalRoot := none
  blobGas := none
  parentState := true
  parentBlock := true
  stop := false
  banned := false
  opens := true
  gas := if f = .gas then 1 else 0
  bloom := if f = .bloom then 1 else 0
  receipts := if f = .receipts then 1 else 0
  bloomOf := fun _ => 0
  rootOf := fun _ => 0
  policy := false
  roots := ⟨fun k => some (if f = ofField k then 1 else 0), fun _ => 0, false⟩
  stateRoot := (if f = .root then 1 else 0, 0)
  setHead := head

def emptyVisits (head : Bool) : Observation :=
  ⟨true, if head then some 0 else none, 0,0,0,0,0,0⟩

-- State commitment and fork selection succeed on this three-block
-- in-memory chain. The standalone write call has no public cursor.
def visitBlock (c : Candidate) (rest : Observation) : Observation :=
  match nodeImport c with
  | .stop reason =>
    let after := match reason with | .post _ => 1 | _ => 0
    let started := match reason with | .processor _ | .post _ => 1 | _ => 0
    {emptyVisits c.setHead with
      ok := false
      bodies := c.inspect.bodyCalled.toNat
      executions := started
      finalized := if started = 1 then c.process.finalized else 0
      states := after}
  | .write head _ =>
    ⟨rest.ok, rest.index.map Nat.succ, rest.bodies + 1, rest.executions + 1,
      rest.finalized + c.process.finalized, rest.states + 1, rest.storedMask * 2 + 1,
      rest.height + head.toNat⟩

def measured (f : Fixture) (atBlock : Nat) (head : Bool) : Observation :=
  let one := fun i => sample (if atBlock = i then f else .valid) head
  if head then
    visitBlock (one 1) (visitBlock (one 2) (visitBlock (one 3) (emptyVisits true)))
  else visitBlock (one 1) (emptyVisits false)

def rowMatches (row : Row) : Bool :=
  measured row.fixture row.atBlock row.head == row.result

-- Exercise nonempty output forwarding separately from the empty-body
-- import overlays. The real signed handlers are checked in processor.
def withReceipt : Candidate :=
  {sample .valid true with
    items := [⟨⟨0,false⟩, {kind := 0x52, receipt := 12, gasAfter := 9, logs := [14]}⟩]
    gas := 9, receipts := 12, bloom := 1
    bloomOf := List.length, rootOf := fun rs => rs.headD 0}

end Ghost.Import
