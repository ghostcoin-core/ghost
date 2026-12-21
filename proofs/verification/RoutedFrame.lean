import FrameRoutes

namespace Ghost.Frame

open Opening (coinSize coinArgument coinLayout dataSize dataArgument dataLayout
  holdSize holdArgument holdLayout nodePurpose coinVersion dataVersion parameter bindingFormat)

def input (x : Opening.Packet) (v n : Nat) (source : Nat → Opening.Source) :=
  (((List.range 42).map (parameter v)) ++ ((List.range n).map source)).map x.value

structure Routed (k : Intent) (l : Opening.Layout) (x : Opening.Packet) (a : Octets) : Prop where
  compatible : Compatible k l x
  fits : l.fits
  bytes : argument (embedded k l x) = a

theorem parameterRoutes :
    (positions coinLayout).take 42 = (List.range 42).map (parameter coinVersion) ∧
    (positions dataLayout).take 42 = (List.range 42).map (parameter dataVersion) ∧
    (positions holdLayout).take 42 = (List.range 42).map (parameter dataVersion) := by
  decide +kernel

theorem fullArgument {k l x} (ok : Compatible k l x) {v : Nat}
    (net : (positions l).take 42 = (List.range 42).map (parameter v)) :
    argument (embedded k l x) =
    ((List.range 42).map (parameter v)).map x.value ++
      ((layout k).start ++ (backToWire k l).map x.value) := by
  have size : 42 ≤ (received l x).length := by
    rw [received,List.length_ofFn]
    exact Nat.le_trans (by decide : 42 ≤ 47) ok.2.1
  rw [argument,wire,← net,List.map_take,positionBytes,← (partitionNetwork _ size).2,
    actualBody]
  rfl

theorem paymentRoute (x : Opening.Packet) :
    Routed .payment coinLayout x (input x coinVersion coinSize coinArgument) := by
  refine ⟨coinSource x,bindingFormat.1,?_⟩
  rw [fullArgument (coinSource x) parameterRoutes.1,coinBytes,input,List.map_append]
  rfl

theorem holdingRoute (x : Opening.Packet) :
    Routed .attest holdLayout x (input x dataVersion holdSize holdArgument) := by
  refine ⟨holdSource x,bindingFormat.2.2.1,?_⟩
  rw [fullArgument (holdSource x) parameterRoutes.2.2,input,List.map_append,← holdBytes]
  rfl

theorem publishRoute {x : Opening.Packet} (h : x.byte nodePurpose = Opening.nodeRelease) :
    Routed .publish dataLayout x (input x dataVersion dataSize dataArgument) := by
  refine ⟨publishSource h,bindingFormat.2.1,?_⟩
  rw [fullArgument (publishSource h) parameterRoutes.2.1,input,List.map_append,← dataBytes.1,
    List.map_cons]
  have code : x.value (.purpose nodePurpose) = 2 := by
    simp [Opening.Packet.value,h,Opening.nodeRelease,Opening.nodeRevoke,Opening.proofRelease]
  rw [code]
  rfl

theorem withdrawRoute {x : Opening.Packet} (h : x.byte nodePurpose = Opening.nodeRevoke) :
    Routed .withdraw dataLayout x (input x dataVersion dataSize dataArgument) := by
  refine ⟨revokeSource h,bindingFormat.2.1,?_⟩
  rw [fullArgument (revokeSource h) parameterRoutes.2.1,input,List.map_append,← dataBytes.1,
    List.map_cons,dataBytes.2]
  have code : x.value (.purpose nodePurpose) = 3 := by
    simp [Opening.Packet.value,h,Opening.proofRevoke]
  rw [code]
  rfl

end Ghost.Frame

#print axioms Ghost.Frame.parameterRoutes
#print axioms Ghost.Frame.fullArgument
#print axioms Ghost.Frame.paymentRoute
#print axioms Ghost.Frame.holdingRoute
#print axioms Ghost.Frame.publishRoute
#print axioms Ghost.Frame.withdrawRoute
