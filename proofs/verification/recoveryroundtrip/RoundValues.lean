import StateHistory
import SlotBytes
import CopyHistory
import HistoryTrim

namespace Ghost.RecoveryRoundtrip

open StateCopy

-- In this one-account projection a raw address and its current-map
-- hash can both be named by the same label in their separate spaces.
-- Slot labels already denote the keys used by the history writer.
structure Base where
  owner : Nat
  disk : Nat → Nat
  slim : PathRecovery.Blob
  word : Nat → StateFinal.Bytes

structure Words (b : Base) : Prop where
  width : ∀ v, (b.word v).length = StateFinal.width
  zero : ∀ v, b.word v = StateFinal.zeroWord ↔ v = 0

def stored (b : Base) (v : Nat) := StateFinal.encodeWord (b.word v)
def blob (v : Stored) : PathRecovery.Blob := v.getD []

def Base.values (b : Base) : Values
  | .account _ => some b.slim
  | .slot _ k => stored b (b.disk k)

structure Point where
  obj : StateFinal.Account
  fields : Fields
  edits : Edits
  slim : PathRecovery.Blob

def start (b : Base) : Point := ⟨StateFinal.fresh true b.disk,{},[],b.slim⟩

structure Only (owner : Nat) (fs : Fields) : Prop where
  accounts : ∀ a, a ≠ owner → fs.accounts a = none
  storages : ∀ a, a ≠ owner → fs.storages a = none
  accountsOrigin : ∀ a, a ≠ owner → fs.accountsOrigin a = none
  storagesOrigin : ∀ a, a ≠ owner → fs.storagesOrigin a = none

structure Ready (b : Base) (p : Point) : Prop where
  well : StateFinal.Well p.obj
  live : p.obj.live = true
  quiet : p.obj.waiting = false
  trace : History id b.values p.fields p.edits
  only : Only b.owner p.fields
  account : current id b.values p.fields (.account b.owner) = some p.slim
  slots : ∀ k, current id b.values p.fields (.slot b.owner k) =
    stored b (StateFinal.book p.obj.cells k)

-- A successful ordinary transaction with a surviving journal dirty for
-- this live account, followed by an intermediate root. The account's
-- new slim encoding is supplied by the account writer.
structure Batch where
  source : StateFinal.Backend
  writes : StateFinal.Writes
  slim : PathRecovery.Blob

def Batch.tx (x : Batch) : StateFinal.Tx := {writes := x.writes, touched := true}

def pending (p : Point) (x : Batch) := StateFinal.nodeTx x.source p.obj x.tx
def target (p : Point) (x : Batch) := StateFinal.patch (StateFinal.book p.obj.cells) x.writes

def unique : List Nat → List Nat
  | [] => []
  | k :: ks => if k ∈ ks then unique ks else k :: unique ks

def action (p : Point) (x : Batch) (k : Nat) :=
  (StateFinal.nodeUpdate ((pending p x).cells k)).2

def changed (p : Point) (x : Batch) :=
  (unique (x.writes.map Prod.fst)).filter (fun k => decide (action p x k ≠ .skip))

-- Use the actual update action and pre-flush trie value, including
-- nil when a slot is deleted. Skipped keys are not emitted.
def output (b : Base) (p : Point) (x : Batch) (k : Nat) :=
  StateFinal.updateBytes b.word ((pending p x).cells k).trie (action p x k)

def emit (b : Base) (v : Nat → Stored) (fs : Fields) (k : Nat) :=
  update id b.values fs (.slot b.owner k) (v k)

def emitted (b : Base) (v : Nat → Stored) (ks : List Nat) : Edits :=
  ks.reverse.map (fun k => (.slot b.owner k,v k))

def phase (b : Base) (p : Point) (x : Batch) : Point :=
  let keys := changed p x
  let values := output b p x
  let rows := keys.foldl (emit b values) p.fields
  let note : Key × Stored := (.account b.owner,some x.slim)
  ⟨StateFinal.nodeRoot (pending p x),
    update id b.values rows note.1 note.2,
    note :: (emitted b values keys ++ p.edits),x.slim⟩

end Ghost.RecoveryRoundtrip
