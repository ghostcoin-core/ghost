import AdapterOrder

namespace Ghost.Frame

def splitNetwork (xs : Octets) : Network :=
  ⟨xs.take 8,(xs.drop 8).take 2,(xs.drop 10).take 32⟩

def splitParts : List Nat → List α → List (List α)
  | [],_ => []
  | w::ws,xs => xs.take w :: splitParts ws (xs.drop w)

def readPacket (k : Intent) (xs : Octets) : Packet :=
  ⟨k, splitNetwork xs, splitParts (layout k).widths (xs.drop (42 + (header k).length))⟩

theorem partitionNetwork (xs : Octets) (size : 42 ≤ xs.length) :
    (splitNetwork xs).fits ∧ (splitNetwork xs).bytes = xs.take 42 := by
  constructor
  · simp only [splitNetwork,Network.fits,List.length_take,List.length_drop]
    omega
  · simp only [Network.bytes,splitNetwork]
    have s1 : xs.drop 10 = (xs.drop 8).drop 2 := by rw [List.drop_drop]
    have join (l : Octets) (m n : Nat) : l.take m ++ (l.drop m).take n = l.take (m+n) := by
      rw [List.take_drop]
      have id : (l.take (m+n)).take m = l.take m := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      conv => lhs; lhs; rw [← id]
      exact List.take_append_drop _ _
    rw [s1,join,join]

theorem partitionParts (ws : List Nat) (xs : Octets) (size : xs.length = ws.sum) :
    (splitParts ws xs).map List.length = ws ∧ (splitParts ws xs).flatten = xs := by
  induction ws generalizing xs with
  | nil =>
    have empty := List.eq_nil_of_length_eq_zero size
    subst xs
    exact ⟨rfl,rfl⟩
  | cons w ws ih =>
    rw [List.sum_cons] at size
    obtain ⟨lens,body⟩ := ih (xs.drop w) (by rw [List.length_drop,size]; omega)
    simp only [splitParts,List.map_cons,List.length_take,List.flatten_cons,lens,body,
      Nat.min_eq_left (show w ≤ xs.length by omega),List.take_append_drop,and_self]

theorem readFrame {k : Intent} {xs : Octets} (size : xs.length = (layout k).size)
    (code : (xs.drop 42).take (header k).length = header k) :
    Valid (readPacket k xs) ∧ fields (readPacket k xs) = xs := by
  rw [(checkedLayouts k).1] at size
  obtain ⟨net,front⟩ := partitionNetwork xs (by omega)
  obtain ⟨lens,body⟩ := partitionParts (layout k).widths (xs.drop (42 + (header k).length))
    (by rw [List.length_drop]; omega)
  refine ⟨⟨net,lens⟩,?_⟩
  simp only [fields,readPacket,front,body]
  rw [← List.drop_drop,← code,List.length_take]
  simp only [List.length_drop,Nat.min_eq_left
    (show (header k).length ≤ xs.length - 42 by omega),List.take_append_drop]

theorem readBack {p : Packet} (ok : Valid p) : readPacket p.purpose (fields p) = p := by
  have split : (fields p).drop 42 = header p.purpose ++ p.parts.flatten := by
    change (p.network.bytes ++ (header p.purpose ++ p.parts.flatten)).drop 42 = _
    rw [← networkWidth ok.1,List.drop_left]
  obtain ⟨valid,full⟩ := readFrame (fieldsWidth ok) (by rw [split,List.take_left])
  exact decodePacket valid ok full

end Ghost.Frame

#print axioms Ghost.Frame.partitionNetwork
#print axioms Ghost.Frame.partitionParts
#print axioms Ghost.Frame.readFrame
#print axioms Ghost.Frame.readBack
