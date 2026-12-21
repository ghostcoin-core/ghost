import FrameNode

namespace Ghost.Frame

theorem mapSplit (f : α → β) (xs : List α) (ws : List Nat) :
    (splitParts ws xs).map (List.map f) = splitParts ws (xs.map f) := by
  induction ws generalizing xs with
  | nil => rfl
  | cons w ws ih =>
    rw [splitParts, List.map_cons,List.map_take,ih,List.map_drop,splitParts]

theorem mapOrder (f : α → β) (k : Intent) (xs : List (List α)) :
    (inOrder k xs []).map (List.map f) = inOrder k (xs.map (List.map f)) [] := by
  rw [inOrder,List.map_map,inOrder]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,pick,List.getElem?_map]
  cases xs[i]? <;> rfl

def positions (l : Opening.Layout) := (List.range l.count).map l.atByte

def backToWire (k : Intent) (l : Opening.Layout) :=
  (inOrder k (splitParts (layout k).widths
    ((positions l).drop (42 + (header k).length))) []).flatten

theorem positionBytes (x : Opening.Packet) (l : Opening.Layout) :
    (positions l).map x.value = received l x := by
  apply List.ext_getElem
  · simp only [positions,List.length_map,List.length_range,received,List.length_ofFn]
  · intro i _ _
    simp only [positions,List.getElem_map,List.getElem_range,received,List.getElem_ofFn]
    rfl

theorem actualBody (k : Intent) (l : Opening.Layout) (x : Opening.Packet) :
    (backToWire k l).map x.value = adapterBody (embedded k l x) := by
  rw [backToWire,List.map_flatten,mapOrder,mapSplit,List.map_drop,positionBytes]
  rfl

open Opening (coinSize coinArgument coinLayout dataSize dataArgument dataLayout
  holdSize holdArgument holdLayout nodePurpose)

theorem coinBytes : backToWire .payment coinLayout = (List.range coinSize).map coinArgument := by
  decide +kernel

theorem dataBytes :
    Opening.Source.purpose nodePurpose :: backToWire .publish dataLayout =
      (List.range dataSize).map dataArgument ∧
    backToWire .publish dataLayout = backToWire .withdraw dataLayout := by
  decide +kernel

theorem holdBytes : Opening.Source.constant 2 :: .constant 2 :: backToWire .attest holdLayout =
    (List.range holdSize).map holdArgument := by decide +kernel

end Ghost.Frame

#print axioms Ghost.Frame.mapSplit
#print axioms Ghost.Frame.mapOrder
#print axioms Ghost.Frame.positionBytes
#print axioms Ghost.Frame.actualBody
#print axioms Ghost.Frame.coinBytes
#print axioms Ghost.Frame.dataBytes
#print axioms Ghost.Frame.holdBytes
