import ReorgBridge
import ValueReadback
import ValueSupport

namespace Ghost.BlockSettlement

open Ghost.Opening (Holder)
open Ghost.Supply (State)
open Ghost.GasFees (Offer Usage Halt charged burned applied)
open Ghost.ValueFlow (Op metered call)

-- One account message with no retained effects besides the value transfer
-- and gas. Call status is distinct from invalidity of the transaction.
structure Transfer where
  payer : Holder
  to : Holder
  offer : Offer
  usage : Usage
  halt : Halt
  deriving DecidableEq

def cost (r : Transfer) := charged r.offer r.usage

def fees (r : Transfer) := burned r.offer r.usage

def writes (miner : Holder) (r : Transfer) : List Op :=
  metered r.payer miner r.offer r.usage (call r.payer r.to r.offer r.halt)

def applyOne (miner : Holder) (s : State) (r : Transfer) : State :=
  applied s r.payer r.to miner r.offer r.usage r.halt

def applyRows (miner : Holder) (s : State) (rows : List Transfer) :=
  rows.foldl (applyOne miner) s

def gas (rows : List Transfer) := (rows.map cost).sum

def loss (rows : List Transfer) := (rows.map fees).sum

-- A typed receipt in this profile has no retained logs. Its observed
-- encoding depends on status and cumulative gas. Treat bytes as labels.
structure Record where
  success : Bool
  cumulative : Nat
  deriving DecidableEq, Repr

def entry (before : Nat) (r : Transfer) : Record :=
  ⟨r.halt == .success, before + cost r⟩

def records : Nat → List Transfer → List Record
  | _, [] => []
  | n, r :: rs => entry n r :: records (n + cost r) rs

def asItem (code : Record → Nat) (r : Record) : Import.Item :=
  ⟨⟨0, false⟩, {kind := TxGate.nodeGhostAccountTxType, receipt := code r, gasAfter := r.cumulative}⟩

def items (code : Record → Nat) (rows : List Transfer) :=
  (records 0 rows).map (asItem code)

theorem countRecords (n : Nat) (rs : List Transfer) :
    (records n rs).length = rs.length := by
  induction rs generalizing n with
  | nil => rfl
  | cons _ _ ih => simp [records, ih]

theorem itemCount (code : Record → Nat) (rs : List Transfer) :
    (items code rs).length = rs.length := by simp [items, countRecords]

theorem gasAppend (a b : List Transfer) : gas (a ++ b) = gas a + gas b := by
  simp [gas]

theorem recordAppend (n : Nat) (a b : List Transfer) :
    records n (a ++ b) = records n a ++ records (n + gas a) b := by
  induction a generalizing n with
  | nil => simp [gas,records]
  | cons r a ih => simp [records,ih,gas,Nat.add_assoc]

theorem atIndex (n : Nat) (a b : List Transfer) (r : Transfer) :
    (records n (a ++ r :: b))[a.length]? = some (entry (n + gas a) r) := by
  rw [recordAppend, ← countRecords n a, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, records]
  rfl

theorem stateAppend (miner : Holder) (s : State) (a b : List Transfer) :
    applyRows miner s (a ++ b) = applyRows miner (applyRows miner s a) b := by
  simp [applyRows]

#print axioms countRecords
#print axioms itemCount
#print axioms gasAppend
#print axioms recordAppend
#print axioms atIndex
#print axioms stateAppend

end Ghost.BlockSettlement
