import IterationCache
import ProcessorOutcome
import Validation

namespace Ghost.Import

-- The body and the processor consume the same list, with two observations
-- of each transaction. Neither stage can reorder or drop a list entry.
structure Item where
  wire : Validation.Tx
  action : Processor.Tx

-- Only the fresh-block path is modelled. A block with known state takes
-- separate paths in insertChain, as do recovery and postponed imports.
structure Candidate where
  items : List Item
  settings : Processor.Block
  headerOK : Bool
  london : Bool
  engineReject : Bool
  uncleHash : Validation.Values
  txHash : Validation.Values
  withdrawalsHash : Option Nat
  withdrawalRoot : Option Nat
  blobGas : Option Nat
  parentState : Bool
  parentBlock : Bool
  stop : Bool
  banned : Bool
  opens : Bool
  gas : Nat
  bloom : Nat
  receipts : Nat
  bloomOf : List Nat → Nat
  rootOf : List Nat → Nat
  policy : Bool
  roots : Validation.Roots
  stateRoot : Validation.Values
  setHead : Bool

def Candidate.body (c : Candidate) : Validation.Body :=
  ⟨false, c.engineReject, c.uncleHash, c.txHash, c.withdrawalsHash,
    c.withdrawalRoot, c.items.map Item.wire, c.blobGas, c.parentState, c.parentBlock⟩

def Candidate.txs (c : Candidate) := c.items.map Item.action
def Candidate.process (c : Candidate) := Processor.process c.settings c.txs

-- Use the processor's actual usedGas and receipts for all three checks.
-- The two functions stand for compiled bloom and receipt root derivation.
def Candidate.post (c : Candidate) (out : Processor.Output) : Validation.Post :=
  ⟨(c.gas, out.gas), (c.bloom, c.bloomOf out.receipts),
    (c.receipts, c.rootOf out.receipts), c.policy, c.roots, c.stateRoot⟩

inductive Stop where
  | header
  | presence (why : Validation.Fault)
  | body (why : Validation.Fault)
  | interrupted
  | banned
  | parent
  | processor (why : Processor.Failure)
  | post (why : Validation.Fault)
  deriving DecidableEq

-- Reaching a write request says nothing about whether it succeeds.
inductive Decision where
  | stop (why : Stop)
  | write (setHead : Bool) (out : Processor.Output)
  deriving DecidableEq

def Candidate.header (c : Candidate) : Option Stop :=
  if c.headerOK then
    (Validation.first (Validation.presenceChecks c.london c.roots)).map Stop.presence
  else some .header

def bodyResult (c : Candidate) : Option Stop := (Validation.validateBody c.body).map Stop.body

def Candidate.inspect (c : Candidate) := Iteration.step bodyResult c c.header

theorem atCursor (blocks : List Candidate) (i : Nat) (warm : Bool) (c : Candidate)
    (found : blocks[i]? = some c) :
    Iteration.run bodyResult blocks (Iteration.stateAt (blocks.map Candidate.header) i warm) .next =
      some (Iteration.stateAt (blocks.map Candidate.header) (i+1) false, some (c, c.inspect)) := by
  exact Iteration.nextAt _ _ _ _ _ _ _ found (by simp [found])

theorem inspectPasses (c : Candidate) :
    c.inspect.error = none ↔
    c.headerOK = true ∧ Validation.first (Validation.presenceChecks c.london c.roots) = none ∧
    Validation.bodyValid c.body := by
  rw [Candidate.inspect, Iteration.stepPasses, Candidate.header, bodyResult]
  cases h : c.headerOK <;> simp [Validation.bodyIff]

theorem sameLength (c : Candidate) : c.body.txs.length = c.txs.length := by
  simp [Candidate.body, Candidate.txs]

-- A successful block's outputs, independently specified by its entries.
def expected (c : Candidate) : Processor.Output :=
  ⟨c.items.map (fun i => i.action.receipt),
    c.items.flatMap (fun i => Processor.visibleLogs i.action),
    (c.txs.getLast?.map Processor.Tx.gasAfter).getD 0⟩

theorem forwarded (c : Candidate) (h : c.process.failure = none) :
    c.process.out = expected c ∧ c.process.finalized = 1 ∧
    c.process.out.receipts.length = c.body.txs.length := by
  rw [Candidate.process] at h ⊢
  rw [Processor.successOutput _ _ h]
  simp [expected, Candidate.txs, Candidate.body, Function.comp_def, List.flatMap_map]

def fields (c : Candidate) : Prop :=
  if c.london then c.roots.readError = false ∧ Validation.complete c.roots
  else Validation.absent c.roots

theorem statePasses (c : Candidate) (out : Processor.Output) :
    Validation.first (Validation.presenceChecks c.london c.roots) = none ∧
    Validation.validateState (c.post out) = none ↔
    Validation.postValid (c.post out) (fields c) := by
  have h := Validation.randomXStateIff c.london (c.post out)
  rw [Validation.firstClear, Validation.clearAppend, ← Validation.firstClear,
    ← Validation.firstClear] at h
  exact h

end Ghost.Import

#print axioms Ghost.Import.atCursor
#print axioms Ghost.Import.inspectPasses
#print axioms Ghost.Import.sameLength
#print axioms Ghost.Import.forwarded
#print axioms Ghost.Import.statePasses
