import PublicBlock
import RegistryRows

namespace Ghost.Registry

def first : Payment := ⟨⟨41,7,33⟩,33,7,1,1⟩
def second : Payment := ⟨⟨42,9,34⟩,34,9,3,3⟩
def pairRoot : Root := ⟨17,[first.carried,second.carried],fun a => if a = 41 then 7 else 9⟩
def given : Verifier := fun n items => n == 17 && items == [first.carried,second.carried]

def pairBlock : List Event :=
  [.other,.root pairRoot,.payment first,.other,.other,.payment second,.other]

def recorded := decisions.all fun (height,p,ok) => check (live (some 100) height) p == ok

theorem rows : recorded = true ∧ decisions.length = 200 ∧ checkedSchemes = 3*65536 := by
  decide +kernel

theorem mixedBlock : process given 17 true pairBlock = true := by decide
theorem stopped : process given 17 false pairBlock = false := by decide
theorem expired : process given 17 (live (some 100) 100) pairBlock = false := by decide
theorem ordinary : process given 17 true [.other,.other] = true := by decide
theorem exampleRead : pairRoot.items[1]? = some second.carried ∧
    pairRoot.snapshot second.carried.account = second.recorded ∧ second.recorded ≠ 0 := by decide

theorem noPermit : process (fun _ _ => false) 17 true pairBlock = false := by decide
theorem wrongOrder : accept given 17 true pairRoot [second,first] = false := by decide
theorem wrongField : accept given 17 true pairRoot [first,{second with hash := 35}] = false := by decide
theorem changed : accept given 17 true pairRoot [first,{second with recorded := 10}] = false := by decide

end Ghost.Registry

#print axioms Ghost.Registry.rows
#print axioms Ghost.Registry.mixedBlock
#print axioms Ghost.Registry.stopped
#print axioms Ghost.Registry.expired
#print axioms Ghost.Registry.ordinary
#print axioms Ghost.Registry.exampleRead
#print axioms Ghost.Registry.noPermit
#print axioms Ghost.Registry.wrongOrder
#print axioms Ghost.Registry.wrongField
#print axioms Ghost.Registry.changed
