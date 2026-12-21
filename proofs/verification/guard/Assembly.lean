import Program
import Runtime

namespace Ghost.Guard

def entry : List Block := [releaseSelector, cancelSelector]
def releaseSteps : List Block :=
  [slotQuery, addHeight, heightGate, addTime, timeGate, addressGate, payCall]
def cancelSteps : List Block :=
  [cancelOffset, cancelLength, markerQuery, settlementQuery, recommitCall]
def program : List Block :=
  entry ++ [failStop] ++ releaseSteps ++ [released] ++ cancelSteps ++ [canceled]

def cleanPush : Op → Bool
  | .push w n => decide (0 < w ∧ w ≤ 32 ∧ n < 256^w)
  | _ => true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem runtimeExact : program.flatMap emit = runtime ∧ runtime.length = 348 := by decide

theorem pushFits : program.all (fun b => b.body.all cleanPush) = true := by decide

theorem destinations :
    (entry.flatMap emit).length = 38 ∧
    ((entry ++ [failStop]).flatMap emit).length = 43 ∧
    ((entry ++ [failStop] ++ releaseSteps ++ [released]).flatMap emit).length = 185 ∧
    [failStop, slotQuery, cancelOffset].all (fun b => (emit b).head? == some 0x5b) = true ∧
    (entry ++ releaseSteps ++ cancelSteps).all (fun b => b.tailByte == 0x57) = true ∧
    failStop.tailByte = 0xfd ∧ emit released = [0] ∧ emit canceled = [0] := by decide

end Ghost.Guard

#print axioms Ghost.Guard.runtimeExact
#print axioms Ghost.Guard.pushFits
#print axioms Ghost.Guard.destinations
