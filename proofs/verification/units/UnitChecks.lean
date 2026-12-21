import UniqueBytes
import UnitRows

namespace Ghost.Units

def conforms (row : Nat × Parts × List Nat) : Bool :=
  let (n,p,bytes) := row
  decide (formatUnits n = p ∧ parse p = some n ∧ word n = bytes ∧ readAmount bytes = some n)

theorem generated : examples.length = 18 ∧ examples.all conforms = true := by decide +kernel

theorem smallest : pay ⟨[0],List.replicate 17 0 ++ [1]⟩ = some 1 := by decide

theorem zeroValue : parse ⟨[0],[0]⟩ = some 0 ∧ pay ⟨[0],[0]⟩ = none ∧
    commitValue (word 0) = none := by decide

theorem decimalPlaces : pay ⟨[0],List.replicate 18 0 ++ [1]⟩ = none := by decide

theorem normalized : pay ⟨[0,0,1],[2,5,0]⟩ = some 1250000000000000000 ∧
    formatUnits 1250000000000000000 = ⟨[1],[2,5]⟩ := by decide +kernel

theorem byteLimit : readAmount (word maximum) = some maximum ∧
    readAmount (word (maximum+1)) = none := by decide +kernel

theorem oneMore : formatUnits maximum =
    ⟨[7,9,2,2,8,1,6,2,5,1,4],[2,6,4,3,3,7,5,9,3,5,4,3,9,5,0,3,3,5]⟩ ∧
    parse ⟨[7,9,2,2,8,1,6,2,5,1,4],[2,6,4,3,3,7,5,9,3,5,4,3,9,5,0,3,3,6]⟩ = none := by
  decide +kernel

end Ghost.Units

#print axioms Ghost.Units.generated
#print axioms Ghost.Units.smallest
#print axioms Ghost.Units.zeroValue
#print axioms Ghost.Units.decimalPlaces
#print axioms Ghost.Units.normalized
#print axioms Ghost.Units.byteLimit
#print axioms Ghost.Units.oneMore
