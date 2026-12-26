import SettlementReopen

namespace Ghost.BlockSettlement

open Ghost.Opening (Holder)
open Ghost.Supply (State)

-- Restrict the simple transfer calculation to the observed account scheme
-- and the empty-code, empty-data, no-access-list success path. A transaction
-- can reserve more than the intrinsic charge before refunding the remainder.
def simple (r : Transfer) :=
  83744 ≤ r.offer.limit ∧ r.usage = ⟨r.offer.limit - 83744,0⟩ ∧ r.halt = .success

theorem plainIsSimple (a b : Holder) (v limit tip room base : Nat) (roomGas : 83744 ≤ limit) :
    simple (plain a b v limit tip room base) := by
  unfold simple plain
  rw [accountCost]
  exact ⟨roomGas,rfl,rfl⟩

theorem unitCharge {r : Transfer} (profile : simple r) : cost r = 83744 := by
  rw [cost,profile.2.1]
  exact counterZero _ _ profile.1

theorem totalCharge {rows : List Transfer} (profile : ∀ r ∈ rows, simple r) :
    gas rows = rows.length * 83744 := by
  induction rows with
  | nil => simp [gas]
  | cons r rs ih =>
    rw [List.forall_mem_cons] at profile
    change cost r + gas rs = (rs.length+1) * 83744
    rw [unitCharge profile.1,ih profile.2,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem receiptCharge {a b : List Transfer} {r : Transfer} {code : Record → Nat}
    {c : Import.Candidate} {h : Bool} {out : Processor.Output}
    (profile : ∀ t ∈ a ++ r :: b, simple t)
    (source : c.items = items code (a ++ r :: b))
    (ok : Import.nodeImport c = .write h out) :
    out.receipts[a.length]? = some (code ⟨true,(a.length+1) * 83744⟩) := by
  have first : ∀ t ∈ a, simple t := fun t ht => profile t (List.mem_append_left _ ht)
  have one := profile r (by simp)
  rw [entryOrder source ok (a := a) (b := b) (r := r) rfl,entry,totalCharge first,
    one.2.2,unitCharge one,Nat.add_mul,Nat.one_mul]
  rfl

theorem selectedCharge {keys : List Holder} {miner : Holder} {s : State}
    {base pool : Nat} {rows : List Transfer} {code : Record → Nat}
    {c : Import.Candidate} {h : Bool} {out : Processor.Output}
    (profile : ∀ r ∈ rows, simple r) (source : c.items = items code rows)
    (ok : Import.nodeImport c = .write h out)
    (valid : allowed keys miner base s pool rows) :
    c.gas = rows.length * 83744 ∧
    (applyRows miner s rows).retired = s.retired + rows.length * 83744 * base ∧
    rows.length * 83744 ≤ pool := by
  have total := (commitments source ok).1.trans (totalCharge profile)
  exact ⟨total,by simpa only [total] using chargedGas source ok valid⟩

theorem maxCount {keys : List Holder} {miner : Holder} {s : State}
    {base : Nat} {rows : List Transfer}
    (profile : ∀ r ∈ rows, simple r) (valid : allowed keys miner base s 30000000 rows) :
    rows.length ≤ 358 := by
  have room := consumes valid
  rw [totalCharge profile] at room
  omega

theorem atLimit : 358 * 83744 + 19648 = 30000000 ∧ 30000000 < 359 * 83744 := by decide

-- A candidate can fail the upfront gas gate even when its final charge fits.
theorem lastReservation :
    357 * 83744 + 83744 ≤ 30000000 ∧
    GasFees.gate ⟨120000,1,0,1,0⟩ 120000 (30000000 - 357 * 83744) = .blockGas ∧
    GasFees.gate ⟨83744,1,0,1,0⟩ 120000 (30000000 - 357 * 83744) = .ok := by decide

#print axioms plainIsSimple
#print axioms unitCharge
#print axioms totalCharge
#print axioms receiptCharge
#print axioms selectedCharge
#print axioms maxCount
#print axioms atLimit
#print axioms lastReservation

end Ghost.BlockSettlement
