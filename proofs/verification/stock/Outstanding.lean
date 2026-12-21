import Effects

namespace Ghost.Stock
open Ghost.Opening Ghost.Supply Ghost.Emission

inductive Chain (p : Profile) (xs : List Holder) (start : Wallets) :
    Nat → State → Inventory → Prop
  | init : Chain p xs start 0 (genesis start) empty
  | next {n s t miner i j} (prior : Chain p xs start n s i)
      (width : n + 1 < 2^64) (txs : Path xs s i t j) (inside : miner ∈ xs) :
    Chain p xs start (n+1) (payMiner t miner (implementation p (n+1))) j

variable {p : Profile} {xs : List Holder} {start : Wallets} {n : Nat}
  {s t : State} {i j : Inventory}

def live (xs : List Holder) (s : State) (i : Inventory) :=
  totalOf s.accounts xs + coins i + dataHeld i + Escrow.reserve s.slots

theorem projectChain (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (h : Chain p xs start n s i) : Branch p xs start n s ∧ Balanced s i := by
  induction h with
  | init => exact ⟨.origin,by simp [Balanced,empty,genesis,total,coins,dataHeld]⟩
  | next _ width txs inside ih =>
    have safe := (completeSupply keys cap ih.1).1
    have change := eraseMany safe ih.2 txs
    exact ⟨.append ih.1 width change.1 inside,change.2⟩

theorem splitPool (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (h : Chain p xs start n s i) :
    s.pool.incoming - s.pool.outgoing = coins i + nodeReserve * i.items := by
  have eq := (projectChain keys cap h).2
  unfold Balanced at eq
  rw [eq,Nat.add_sub_cancel_left]
  rfl

theorem fullValue (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (h : Chain p xs start n s i) :
    s.pool.held = Escrow.reserve s.slots ∧
    totalOf s.accounts xs + coins i + dataHeld i + Escrow.reserve s.slots + s.retired =
      totalOf start xs + issued p n := by
  have a := retainedEquation keys cap (projectChain keys cap h).1
  refine ⟨a.2.1,?_⟩
  have eq := a.2.2
  rw [circulating,splitPool keys cap h,← Nat.add_assoc] at eq
  exact eq

theorem zeroStart (keys : xs.Nodup) (zero : totalOf start xs = 0)
    (h : Chain p xs start n s i) : live xs s i + s.retired = issued p n := by
  have cap : totalOf start xs < 2^255 := by rw [zero]; decide
  simpa only [zero,Nat.zero_add] using (fullValue keys cap h).2

theorem sameHeightValue (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (a : Chain p xs start n s i) (b : Chain p xs start n t j) :
    live xs s i + s.retired = live xs t j + t.retired :=
  (fullValue keys cap a).2.trans (fullValue keys cap b).2.symm

theorem supplied (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (h : Chain p xs start n s i) :
    live xs s i ≤ totalOf start xs + issued p n ∧ live xs s i < 2^256 ∧
    coins i + dataHeld i ≤ totalOf start xs + issued p n := by
  have a := (fullValue keys cap h).2
  have b := noOverflow cap (projectChain keys cap h).1
  unfold live
  omega

theorem oneNote (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (h : Chain p xs start n s i) {amt} (member : amt ∈ i.coins) :
    amt + nodeReserve * i.items ≤ s.pool.incoming - s.pool.outgoing ∧
    amt + dataHeld i ≤ totalOf start xs + issued p n := by
  obtain ⟨a,b,found⟩ := List.append_of_mem member
  have bound : amt ≤ coins i := by
    simp only [coins,found,List.sum_append_nat,List.sum_cons]
    omega
  rw [splitPool keys cap h]
  exact ⟨Nat.add_le_add_right bound _,Nat.le_trans (Nat.add_le_add_right bound _) (supplied keys cap h).2.2⟩

theorem dataCap (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (h : Chain p xs start n s i) :
    i.items ≤ (totalOf start xs + issued p n) / nodeReserve := by
  apply (Nat.le_div_iff_mul_le (show 0 < nodeReserve by decide)).2
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.le_add_left _ (coins i)) (supplied keys cap h).2.2

theorem noBalanceLeft (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (h : Chain p xs start n s i) (settled : s.pool.incoming = s.pool.outgoing) :
    coins i = 0 ∧ i.items = 0 := by
  have a := splitPool keys cap h
  rw [settled,Nat.sub_self,reserveValue] at a
  omega

end Ghost.Stock

#print axioms Ghost.Stock.projectChain
#print axioms Ghost.Stock.splitPool
#print axioms Ghost.Stock.fullValue
#print axioms Ghost.Stock.zeroStart
#print axioms Ghost.Stock.sameHeightValue
#print axioms Ghost.Stock.supplied
#print axioms Ghost.Stock.oneNote
#print axioms Ghost.Stock.dataCap
#print axioms Ghost.Stock.noBalanceLeft
