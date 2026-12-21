import PublishedModulus
import RestoreGrid
import RestoreShoup
import RestoreSwitch
import RestoreRows

namespace Ghost.PIR

def agrees (s : Sample) : Bool :=
  decide (s.left < q ∧ s.right < q ∧
    addMod s.left s.right = s.sum ∧ subMod s.left s.right = s.difference ∧
    mulMod s.left s.right = s.product ∧ shoup s.right = s.factor ∧
    mulShoup s.left s.right s.factor = s.fixed ∧ s.product = s.fixed ∧
    mul64 s.left s.right = ⟨s.high,s.low⟩ ∧ reduce128 ⟨s.high,s.low⟩ = s.product ∧
    quotient s.left = s.rounded ∧ switchModulus s.left = s.answer)

theorem checkedRows : cases.length = 12 ∧ cases.all agrees = true := by decide +kernel

theorem gridEdge : gridIndex maxCols (maxRows-1) (maxCols-1) (n-1) = 2^39-1 := by decide

theorem maximumSum :
    2^113 ≤ maxCols * ((q-1)*(q-1)) ∧ maxCols * ((q-1)*(q-1)) < 2^114 := by decide

theorem edgeProducts :
    mulShoup (q-1) (q-1) (shoup (q-1)) = 1 ∧
    reduce128 (mul64 (q-1) (q-1)) = 1 ∧ (mul64 (q-1) (q-1)).high ≠ 0 := by decide

theorem firstChange :
    switchModulus (2^21-1) = 0 ∧ switchModulus (2^21) = 1 := by decide

theorem residueAtEnd :
    switchModulus (q-2^21) = mask ∧ switchModulus (q-2^21+1) = 0 := by decide

theorem fullWidth :
    let x := maxCols * ((q-1)*(q-2^35-1))
    2^113 ≤ x ∧ x < 2^114 ∧
    reduce128 (splitAtWord x) = 562949953437696 ∧
    switchModulus (x%q) = 134217728 := by decide

end Ghost.PIR

#print axioms Ghost.PIR.checkedRows
#print axioms Ghost.PIR.gridEdge
#print axioms Ghost.PIR.maximumSum
#print axioms Ghost.PIR.edgeProducts
#print axioms Ghost.PIR.firstChange
#print axioms Ghost.PIR.residueAtEnd
#print axioms Ghost.PIR.fullWidth
