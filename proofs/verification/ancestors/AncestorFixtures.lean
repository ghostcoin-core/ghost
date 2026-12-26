import AncestorBridge

namespace Ghost.Ancestors
open Ghost.Routing

inductive StateView where
  | cold
  | available
  | recoverable
  | cannotRestore
deriving DecidableEq, Repr

inductive Lane where
  | newBlock
  | canonical
  | stored
  | sameRoot
  | stoppedWrite
  | otherError
deriving DecidableEq, Repr

structure Input where
  bytes : UInt64
  view : StateView
  lane : Lane
deriving DecidableEq, Repr

structure Trial where
  -- none selects detached recovery. A side trial begins at the given
  -- zero-based iterator index. Block labels and call numbers start at 1.
  sideIndex : Option Nat
  chain : List Input
  fork : Fork
  stopLookup : Nat
  stopImport : Nat
  failImport : Nat
deriving DecidableEq, Repr

def fixtureError (tag : Nat) : Err := some (.supplied tag {})

def trialInput (t : Trial) (arg : Input × Nat) : Candidate :=
  let row := arg.1
  let id := arg.2
  let block : Block := ⟨⟨id, UInt64.ofNat id⟩, id - 1, id, row.bytes⟩
  let entry : Link := {
    block := block
    available := row.view == .available
    recoverable := row.view == .recoverable || row.view == .cannotRestore
    restoreError := if row.view = .cannotRestore then fixtureError 710 else none
    stopAfterLookup := t.stopLookup == id
    stopBeforeImport := t.stopImport == id
    importError := if t.failImport = id then fixtureError 711 else none
  }
  let canon : Option Canonical := match row.lane with
    | .canonical => some ⟨id, id, some (10 * id)⟩
    | .sameRoot => some ⟨id + 100, id, none⟩
    | _ => none
  ⟨entry, some (.supplied id { pruned := row.lane != .otherError }),
    canon, row.lane == .stored, 10 * (id - 1), 1, row.lane == .stoppedWrite⟩

def trialSources (t : Trial) (batch : List Candidate) : Sources where
  head := UInt64.ofNat (batch.length + 1)
  fork := fun _ => t.fork
  headers := fun k => ((batch.take k.hash).map Candidate.link).reverse
  blocks := fun k => ((batch.take (k.hash - 1)).map Candidate.link).reverse
  submit := fun n rows =>
    ⟨⟨40 + rows.length, if t.failImport = n + 1 then fixtureError 711 else none⟩,
      t.stopImport == n + 1⟩

-- The observed pair is the side helper's index and error, or the
-- detached helper's hash label and error.
def execute (t : Trial) : Option (List Action × Nat × Err) := do
  let batch := (t.chain.zipIdx 1).map (trialInput t)
  let src := trialSources t batch
  match t.sideIndex with
  | some i =>
    let first ← batch[i]?
    let result := side src i first (batch.drop (i+1))
    some (result.actions, result.out.index, result.out.err)
  | none =>
    let first ← batch.getLast?
    let tip := first.link
    let result := recover tip (src.blocks tip.block.key)
    some (result.actions, result.out.hash, result.out.err)

end Ghost.Ancestors
