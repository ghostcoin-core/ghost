import BindingEvidence
import BindingStream

namespace Ghost.BindingFlow.Sample

def AtCapacity (x : Observation) : Prop :=
  x.used = 29963112 ∧ x.limit - x.used = 36888 ∧ x.receipts.length = 714 ∧
  (x.after.map Account.amount).sum + x.used * x.base =
    (x.before.map Account.amount).sum + x.reward ∧
  ∀ r, Registry.Authorized false (payment (digest x) r) → charge r ≤ r.order.limit →
    ¬ Funded (keys x) x.miner (initial x) x.base x.limit (entries x ++ [r])

theorem ticketCount (base before : Nat) (rs : List Row) :
    (tickets base before rs).length = rs.length := by
  induction rs generalizing before with
  | nil => rfl
  | cons r rs ih => simp [tickets,ih]

theorem maximum {x : Observation} (ok : Agrees x) (count : x.payments.length = 713) :
    AtCapacity x := by
  have bill := (used ok).1
  rw [count] at bill
  have size : (entries x).length = 713 := by simp [entries,count]
  exact ⟨bill,by rw [ok.limit,bill],
    by rw [ok.receipts]; simp [receiptRows,ticketCount,size],
    observedTotal ok,full ok.admitted ok.funded size ok.limit⟩

theorem capacityFromGas {x : Observation} (ok : Agrees x) (limit : x.used = 29963112) :
    x.payments.length = 713 ∧ AtCapacity x := by
  have eq := (used ok).1
  have n : x.payments.length = 713 := by omega
  exact ⟨n,maximum ok n⟩

#print axioms ticketCount
#print axioms maximum
#print axioms capacityFromGas

end Ghost.BindingFlow.Sample
