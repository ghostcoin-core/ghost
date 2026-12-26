import BindingCoverage

namespace Ghost.BindingFlow

open Ghost.BlockSettlement
open Ghost.Opening (Holder)
open Ghost.Supply (State Safe stock)
open Ghost.Registry (Verifier Root)

def rows (base : Nat) (rs : List Row) := rs.map (transfer base)

def rescueCount (rs : List Row) := (rs.filter fun r => r.order.declared == 3).length

def due (rs : List Row) := 42024 * rs.length + 512 * rescueCount rs

variable {digest : Hash} {verify : Verifier} {network : Nat} {rescue : Bool}
    {root : Root} {n : Nonces} {rs : List Row}
    {keys : List Holder} {miner : Holder} {s : State} {base pool : Nat}

theorem splitDue (a b : List Row) : due (a ++ b) = due a + due b := by
  simp only [due,rescueCount,List.filter_append,List.length_append,Nat.mul_add]
  omega

theorem countBounds (a : List Row) : 42024 * a.length ≤ due a ∧ due a ≤ 42536 * a.length := by
  have bound : rescueCount a ≤ a.length := List.length_filter_le _ _
  unfold due
  omega

theorem exactGas (ok : Admitted digest verify network rescue root n rs) (base : Nat)
    (a : List Row) (part : ∀ r ∈ a, r ∈ rs) : gas (rows base a) = due a := by
  induction a with
  | nil => rfl
  | cons r a ih =>
    have member := part r (by simp)
    have chargeEq := exactCharge base (gasRoom ok _ member).2
    have tail := ih (fun t h => part t (List.mem_cons_of_mem _ h))
    change cost (transfer base r) + gas (rows base a) = _
    rw [chargeEq,tail]
    rcases chargeCases (orderedKeys ok _ member).1 with ⟨scheme,amount⟩ | ⟨_,scheme,amount⟩ <;>
      simp [due,rescueCount,scheme,amount] <;> omega

theorem noRescue (ok : Admitted digest verify network false root n rs) :
    due rs = 42024 * rs.length := by
  have none : rescueCount rs = 0 := by
    unfold rescueCount
    rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
    intro r mem
    simp [(ordinary ok rfl r mem).1]
  simp [due,none]

-- Funding is tested against each intermediate state and remaining gas pool.
structure Funded (keys : List Holder) (miner : Holder) (s : State) (base pool : Nat)
    (rs : List Row) : Prop where
  safe : Safe keys s
  producer : miner ∈ keys
  charges : allowed keys miner base s pool (rows base rs)

def balances (miner : Holder) (s : State) (base : Nat) (rs : List Row) :=
  applyRows miner s (rows base rs)

theorem safeAfter (funds : Funded keys miner s base pool rs) :
    Safe keys (balances miner s base rs) ∧
    stock keys (balances miner s base rs) = stock keys s :=
  retainedBalances funds.safe funds.producer funds.charges

theorem escrowUnchanged (a : List Row) (miner : Holder) (s : State) (base : Nat) :
    (balances miner s base a).pool = s.pool ∧ (balances miner s base a).slots = s.slots := by
  induction a generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons r a ih =>
    have rest := ih (applyOne miner s (transfer base r))
    exact ⟨rest.1,rest.2⟩

variable (ok : Admitted digest verify network rescue root n rs)
    (funds : Funded keys miner s base pool rs)
include ok funds

theorem fits : due rs ≤ pool := by
  rw [← exactGas ok base rs (fun _ h => h)]
  exact consumes funds.charges

theorem capacity (blockLimit : pool ≤ 30000000) : rs.length ≤ 713 := by
  have h := fits ok funds
  have low := (countBounds rs).1
  omega

theorem lossExact :
    (balances miner s base rs).retired = s.retired + due rs * base := by
  rw [balances,totalLoss,feeProduct funds.charges,exactGas ok base rs (fun _ h => h)]

theorem conservation :
    Opening.totalOf (balances miner s base rs).accounts keys + due rs * base =
      Opening.totalOf s.accounts keys := by
  have eq := (safeAfter funds).2
  unfold stock at eq
  rw [lossExact ok funds,(escrowUnchanged rs miner s base).1] at eq
  omega

theorem atGate {a b : List Row} {r : Row} (split : rs = a ++ r :: b) :
    GasFees.Eligible (offer base r.order)
      ((balances miner s base a).accounts r.order.payer) (pool - due a) := by
  subst rs
  have h := funds.charges
  simp only [rows,List.map_append,List.map_cons] at h
  have step := (initialSegment _ _).mp h
  have room := (admitsHead step.2).1
  have prior := exactGas ok base a (fun t mem => List.mem_append_left _ mem)
  rw [← prior]
  exact room

#print axioms splitDue
#print axioms countBounds
#print axioms exactGas
#print axioms noRescue
#print axioms safeAfter
#print axioms escrowUnchanged
#print axioms fits
#print axioms capacity
#print axioms lossExact
#print axioms conservation
#print axioms atGate

end Ghost.BindingFlow
