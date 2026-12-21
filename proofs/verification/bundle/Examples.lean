import Observed
import Limits

namespace Ghost.Bundle

def result (u beta : Nat) : Option (Nat × Nat × Nat) :=
  if charge u firstGas < modulus ∧ firstGas * beta ≤ charge u firstGas then
    some (charge u firstGas, burn u firstGas beta, tip u firstGas beta)
  else none

theorem exactReference (u beta : Nat) :
    (result u beta).isSome = true ↔ covered u firstGas beta := by
  rw [coverIff (by decide : 0 < firstGas)]
  unfold result
  split <;> simp_all

theorem observedGas :
    Observed.gasRows.length = 7 ∧
    Observed.gasRows.all (fun (n, bytes, gas, limit) =>
      payloadBytes n == bytes && reserve n == gas && capacity gas == limit) = true := by
  decide

set_option maxHeartbeats 1000000 in
theorem observedFees :
    Observed.feeRows.length = 56 ∧
    Observed.feeRows.all (fun (u, beta, value) => result u beta == value) = true := by
  decide

end Ghost.Bundle

#print axioms Ghost.Bundle.exactReference
#print axioms Ghost.Bundle.observedGas
#print axioms Ghost.Bundle.observedFees
