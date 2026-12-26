import SettlementRows

namespace Ghost.BlockSettlement

open Ghost.Opening (Holder)
open Ghost.Supply (State Safe)
open Ghost.GasFees (gate Eligible)
open Ghost.ValueFlow (Block)

-- Keep the running pool in the input to the next gate. A funded first
-- transaction says nothing about a later one by the same payer.
def allowed (keys : List Holder) (miner : Holder) (base : Nat) :
    State → Nat → List Transfer → Prop
  | _, _, [] => True
  | s, pool, r :: rs =>
      r.payer ∈ keys ∧ r.to ∈ keys ∧ r.offer.base = base ∧
      gate r.offer (s.accounts r.payer) pool = .ok ∧ r.usage.left ≤ r.offer.limit ∧
      allowed keys miner base (applyOne miner s r) (pool - cost r) rs

variable {keys : List Holder} {miner : Holder} {s : State} {base pool : Nat}
  {rs : List Transfer}

theorem admitsHead {r : Transfer} (ok : allowed keys miner base s pool (r :: rs)) :
    Eligible r.offer (s.accounts r.payer) pool ∧ cost r ≤ pool := by
  obtain ⟨_,_,_,buy,left,_⟩ := ok
  have paid := GasFees.accepted.mp buy
  have total := (GasFees.gasIdentity left).2.2.2.2.1
  have room := paid.gasRoom
  unfold cost
  exact ⟨paid,by omega⟩

theorem consumes (ok : allowed keys miner base s pool rs) : gas rs ≤ pool := by
  induction rs generalizing s pool with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have head := (admitsHead ok).2
    have tail := ih ok.2.2.2.2.2
    change cost r + gas rs ≤ pool
    omega

theorem initialSegment (a b : List Transfer) :
    allowed keys miner base s pool (a ++ b) ↔
    allowed keys miner base s pool a ∧
    allowed keys miner base (applyRows miner s a) (pool - gas a) b := by
  induction a generalizing s pool with
  | nil => simp [allowed,applyRows,gas]
  | cons r a ih =>
    simp only [List.cons_append, allowed, ih, gas, List.map_cons,
      List.sum_cons, Nat.sub_sub, applyRows, List.foldl_cons, and_assoc]

theorem recordBound {a b : List Transfer} {r : Transfer}
    (ok : allowed keys miner base s pool (a ++ r :: b)) (width : pool < 2^64) :
    (entry (gas a) r).cumulative ≤ pool ∧ (entry (gas a) r).cumulative < 2^64 := by
  have total := consumes ok
  rw [gasAppend] at total
  change gas a + (cost r + gas b) ≤ pool at total
  change gas a + cost r ≤ pool ∧ gas a + cost r < 2^64
  omega

theorem rowBlock (start : Safe keys s) (producer : miner ∈ keys)
    (ok : allowed keys miner base s pool rs) :
    Block keys s (rs.flatMap (writes miner)) (applyRows miner s rs) := by
  induction rs generalizing s pool with
  | nil => exact .unmetered (.done s)
  | cons r rs ih =>
    have eligible := (admitsHead ok).1
    obtain ⟨source,dest,_,_,valid,rest⟩ := ok
    have h := ValueFlow.publicBlock start source dest producer eligible valid r.halt
    exact .join h (ih (ValueFlow.preserveBlock start h).1 rest)

theorem retainedBalances (start : Safe keys s) (producer : miner ∈ keys)
    (ok : allowed keys miner base s pool rs) :
    Safe keys (applyRows miner s rs) ∧
    Supply.stock keys (applyRows miner s rs) = Supply.stock keys s :=
  let held := ValueFlow.preserveBlock start (rowBlock start producer ok)
  ⟨held.1,held.2.1⟩

theorem oneLoss (miner : Holder) (s : State) (r : Transfer) :
    (applyOne miner s r).retired = s.retired + fees r := by
  simp [applyOne,GasFees.applied,GasFees.settle,GasFees.callState,fees]
  split <;> rfl

theorem totalLoss (miner : Holder) (s : State) (rs : List Transfer) :
    (applyRows miner s rs).retired = s.retired + loss rs := by
  induction rs generalizing s with
  | nil => exact (Nat.add_zero _).symm
  | cons r rs ih =>
    change (applyRows miner (applyOne miner s r) rs).retired = s.retired + (fees r + loss rs)
    rw [ih,oneLoss,Nat.add_assoc]

theorem feeProduct (ok : allowed keys miner base s pool rs) :
    loss rs = gas rs * base := by
  induction rs generalizing s pool with
  | nil => exact (Nat.zero_mul base).symm
  | cons r rs ih =>
    obtain ⟨_,_,eq,_,_,rest⟩ := ok
    change cost r * r.offer.base + loss rs = (cost r + gas rs) * base
    rw [ih rest,eq,Nat.add_mul]

#print axioms admitsHead
#print axioms consumes
#print axioms initialSegment
#print axioms recordBound
#print axioms rowBlock
#print axioms retainedBalances
#print axioms oneLoss
#print axioms totalLoss
#print axioms feeProduct

end Ghost.BlockSettlement
