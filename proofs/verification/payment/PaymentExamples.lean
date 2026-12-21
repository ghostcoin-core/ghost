import PaymentSamples

namespace Ghost.PaymentBridge

set_option maxHeartbeats 1200000

theorem frame1 : raw network1 bindings1 = input1 := by decide +kernel

theorem frame2 : raw network2 bindings2 = input2 := by decide +kernel

theorem frame3 : raw network3 bindings3 = input3 := by decide +kernel

theorem frame4 : raw network4 bindings4 = input4 := by decide +kernel

def firstRow : Registry.Binding := ⟨4,5,6⟩
def another : Registry.Binding := ⟨4,5,7⟩
def first : Registry.Payment := ⟨firstRow,6,5,1,1⟩
def second : Registry.Payment := ⟨another,7,5,1,1⟩
def pair : Rows := [firstRow,another]
def root : Registry.Root := ⟨12,pair,fun _ => 5⟩
def two : List Registry.Event := [.root root,.payment first,.other,.payment second]
def exampleCheck : Registry.Verifier := fun n xs => raw n xs == raw 12 pair

theorem orderedPair : Registry.process exampleCheck 12 false two = true := by decide
theorem positions : (raw 12 pair).length = 179 ∧
    (raw 12 pair)[94]? = some 6 ∧ (raw 12 pair)[178]? = some 7 := by decide

theorem changed : Registry.accept exampleCheck 12 false root
    [first,{ second with recorded := 9 }] = false := by decide
theorem changedMessage : Registry.accept exampleCheck 12 false root
    [first,{ second with hash := 6 }] = false := by decide
theorem switched : Registry.accept exampleCheck 12 false root [second,first] = false := by decide

end Ghost.PaymentBridge

#print axioms Ghost.PaymentBridge.frame1
#print axioms Ghost.PaymentBridge.frame2
#print axioms Ghost.PaymentBridge.frame3
#print axioms Ghost.PaymentBridge.frame4
#print axioms Ghost.PaymentBridge.orderedPair
#print axioms Ghost.PaymentBridge.positions
#print axioms Ghost.PaymentBridge.changed
#print axioms Ghost.PaymentBridge.changedMessage
#print axioms Ghost.PaymentBridge.switched
