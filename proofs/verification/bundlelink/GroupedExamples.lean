import BundleEnvelope
import GroupedSizes

namespace Ghost.Grouped
open Bundle

def measured (r : Nat × Nat × Nat × Nat × Nat × Nat) :=
  let (n, bytes, root, gas, sum, limit) := r
  bytes == 1 + payloadBytes n && root == RootWire.byteCount .bundle n &&
    gas == reserve n && limit == capacity blockLimit &&
    2 * sum == n * (3 * n + 1)

theorem reference :
    observations.map Prod.fst = [1,2,8,29,30,31,32,232,233,1408] ∧
    observations.all measured = true := by decide

theorem limits : reserve 31 ≤ blockLimit ∧ blockLimit < reserve 32 ∧
    32 ≤ Layers.capacity ∧ Layers.capacity = 232 ∧ 233 ≤ wireLimit ∧
    1 + payloadBytes wireLimit = 2463501 := by decide

theorem order : rowOffset 0 = 8 ∧ rowOffset 2 = 0 ∧ rowOffset 10 = 79 ∧
    rowOffset 42 = 47 ∧ rowOffset 106 = 143 ∧ rowOffset 158 = 195 ∧
    rowOffset 190 = 227 ∧ rowOffset 570 = 607 ∧ rowOffset 585 = 622 := by decide

theorem disjoint (i j : Fin Bundle.bodyBytes) (eq : rowOffset i.val = rowOffset j.val) :
    i = j := by
  apply Fin.ext
  unfold rowOffset at eq
  repeat' first | (solve | omega) | split at eq

theorem kept (x y z : Opening.Packet) (a b : Payment Nat) :
    effects [⟨x,.success a⟩,⟨y,.skip 2⟩,⟨z,.success b⟩] = [x,z] := rfl

end Ghost.Grouped

#print axioms Ghost.Grouped.reference
#print axioms Ghost.Grouped.limits
#print axioms Ghost.Grouped.order
#print axioms Ghost.Grouped.disjoint
#print axioms Ghost.Grouped.kept
