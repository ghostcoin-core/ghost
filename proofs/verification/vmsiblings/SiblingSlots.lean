import RevisionCursors

namespace Ghost.VMSiblings

open Ghost.VMFlow
open Ghost.VMStateful (active hidden Holds clean hiddenFocus)
open Ghost.VMCalls (CounterInvariant credits reserves Cell)

-- A visible cell at key zero always precedes the parked account's
-- accounting cells. Retain that visible cell when a frame is suspended.
def Front (xs : List Slot) := ∃ c rest, xs = ⟨0,c⟩ :: rest

def pack (xs parked : List Slot) : List Slot :=
  xs.take 1 ++ hidden parked ++ xs.drop 1

theorem holds {xs : List Slot} (ready : Front xs) (parked : List Slot) :
    Holds parked (pack xs parked) := by
  obtain ⟨c,rest,rfl⟩ := ready
  exact ⟨c,rest,rfl⟩

theorem unpack {x y : List Slot} (kept : Holds y x) :
    Front (active y x) ∧ pack (active y x) y = x := by
  obtain ⟨c,rest,rfl⟩ := kept
  have st : active y (⟨0,c⟩ :: (hidden y ++ rest)) = ⟨0,c⟩ :: rest := by
    simp [active,show y.length = (hidden y).length by simp [hidden]]
  rw [st]
  exact ⟨⟨c,rest,rfl⟩,rfl⟩

theorem unpacked {x : List Slot} (ready : Front x) (y : List Slot) :
    active y (pack x y) = x := by
  obtain ⟨c,rest,rfl⟩ := ready
  change active y (⟨0,c⟩ :: (hidden y ++ rest)) = _
  simp [active,show y.length = (hidden y).length by simp [hidden]]

-- Includes the original value used by gas computation even after a
-- clear and restoration in different invocations of the same code.
theorem packedCell {xs : List Slot} (ready : Front xs) (p : Program) (other : List Slot)
    (key : Nat) : (focus p key (pack xs other)).cell = (focus p key xs).cell := by
  obtain ⟨c,rest,rfl⟩ := ready
  change (focus p key (⟨0,c⟩ :: (hidden other ++ rest))).cell = _
  rw [focusCons,focusCons]
  by_cases hit : 0 = key
  · rw [if_pos hit,if_pos hit]
  · rw [if_neg hit,if_neg hit,hiddenFocus p (Ne.symm hit)]

theorem packedRead {xs : List Slot} (ready : Front xs) (p : Program) (other : List Slot) :
    readSlot p (pack xs other) = readSlot p xs := by
  funext key
  exact congrArg Cell.current (packedCell ready p other key)

theorem activeRead {x y : List Slot} (kept : Holds y x) (p : Program) :
    readSlot p (active y x) = readSlot p x := by
  rw [← packedRead (unpack kept).1 p y,(unpack kept).2]

theorem packedPrice {xs : List Slot} (ready : Front xs) (other : List Slot) :
    credits (cells (pack xs other)) = credits (cells xs) + credits (cells other) ∧
    reserves (cells (pack xs other)) = reserves (cells xs) + reserves (cells other) := by
  obtain ⟨c,rest,rfl⟩ := ready
  simp [credits,reserves,cells,pack,hidden,List.map_map,Function.comp_def,Nat.add_comm,
    Nat.add_left_comm]

theorem rotate {x y : List Slot} (kept : Holds y x) (front : Front y) :
    credits (cells (pack y (active y x))) = credits (cells x) ∧
    reserves (cells (pack y (active y x))) = reserves (cells x) := by
  obtain ⟨old,eq⟩ := unpack kept
  obtain ⟨c,r⟩ := packedPrice old y
  rw [eq] at c r
  rw [(packedPrice front _).1,(packedPrice front _).2,c,r]
  exact ⟨Nat.add_comm _ _,Nat.add_comm _ _⟩

theorem priced {budget gas counter grant limit : Nat} {x y : List Slot}
    (old : CounterInvariant budget gas counter (cells x)) (kept : Holds y x) (front : Front y)
    (width : limit < 2^63) (bound : grant + budget ≤ gas + limit) :
    CounterInvariant limit grant counter (cells (pack y (active y x))) := by
  obtain ⟨_,clears,paid⟩ := old
  obtain ⟨credit,reserve⟩ := rotate kept front
  exact ⟨width,by omega,by omega⟩

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.holds
#print axioms Ghost.VMSiblings.unpack
#print axioms Ghost.VMSiblings.unpacked
#print axioms Ghost.VMSiblings.packedCell
#print axioms Ghost.VMSiblings.packedRead
#print axioms Ghost.VMSiblings.activeRead
#print axioms Ghost.VMSiblings.packedPrice
#print axioms Ghost.VMSiblings.rotate
#print axioms Ghost.VMSiblings.priced
