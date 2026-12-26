import RoundRun
import CommitRules

namespace Ghost.RecoveryRoundtrip

open StateCopy PathRecovery

-- Unchanged accounts remain opaque and can occupy any other address.
def render (bg : Image) (b : Base) (slim : Blob) (values : Nat → Nat) : Image :=
  put bg b.owner (some ⟨slim,fun k => blob (stored b (values k))⟩)

def parent (bg : Image) (b : Base) := render bg b b.slim b.disk

-- Read the staged maps, falling back to the parent only for misses.
-- A present deletion is represented by some none and does not fall back.
def post (bg : Image) (b : Base) (p : Point) : Image :=
  let get := current id b.values p.fields
  put bg b.owner (some ⟨blob (get (.account b.owner)),fun k => blob (get (.slot b.owner k))⟩)

theorem transfer (fs : Fields) (key : StateCopy.Key) :
    commitRows fs key = first fs key := by
  cases key <;> rfl

def original (p : Point) (key : StateCopy.Key) := blob ((commitRows p.fields key).getD none)

def oldSlot (b : Base) (p : Point) (k : Nat) : Slot :=
  ⟨k,original p (.slot b.owner k)⟩

def row (b : Base) (p : Point) : Entry :=
  ⟨b.owner,original p (.account b.owner),(keys b p).map (oldSlot b p)⟩

variable {b : Base} {p : Point} {xs : StateFinal.Writes}

theorem postValues (bg : Image) (r : Result b p xs) :
    post bg b p = render bg b p.slim (StateFinal.patch b.disk xs) := by
  simp only [post,render,r.ready.account,r.ready.slots,r.value]
  rfl

theorem originKnown (r : Ready b p) (key : StateCopy.Key)
    (hit : (newest key p.edits).isSome = true) : first p.fields key = some (b.values key) := by
  rw [originalEntry separate r.trace]
  cases e : newest key p.edits with
  | none => simp [e] at hit
  | some v => rfl

theorem oldAccount (r : Result b p xs) : (row b p).old = b.slim := by
  unfold row original
  rw [transfer,originKnown r.ready _ r.owner]
  rfl

theorem oldValue (r : Ready b p) (k : Nat) (hit : k ∈ keys b p) :
    (oldSlot b p k).old = blob (stored b (b.disk k)) := by
  unfold oldSlot original
  rw [transfer,originKnown r _ ((keyPresent _ _ _).mp hit)]
  rfl

theorem omittedValue (r : Ready b p) (k : Nat) (miss : k ∉ keys b p) :
    current id b.values p.fields (.slot b.owner k) = stored b (b.disk k) := by
  have absent : newest (.slot b.owner k) p.edits = none := by
    cases e : newest (.slot b.owner k) p.edits with
    | none => rfl
    | some val => exact False.elim (miss ((keyPresent _ _ _).mpr (by rw [e]; rfl)))
  exact (untouched separate r.trace _ absent).2

theorem rowKeys (b : Base) (p : Point) : (row b p).slots.map Slot.key = keys b p := by
  simp [row,oldSlot,Function.comp_def]

theorem originals (bg : Image) (words : Words b) (run : Run b p xs) :
    Delta (parent bg b) (post bg b p) [row b p] := by
  have r := reached words run
  constructor
  · intro e mem
    obtain rfl := List.mem_singleton.mp mem
    have addr : (row b p).address = b.owner := rfl
    rw [addr]
    simp only [parent,render,post,put,↓reduceIte]
    refine ⟨oldAccount r,by simp,⟨?_,?_⟩⟩
    · intro s hit
      obtain ⟨k,inside,rfl⟩ := List.mem_map.mp hit
      exact oldValue r.ready k inside
    · intro k miss
      rw [rowKeys] at miss
      simp only [contents,omittedValue r.ready k miss]
  · intro a miss
    have ne : a ≠ b.owner := by simpa [row] using miss
    simp [post,parent,render,put,ne]

end Ghost.RecoveryRoundtrip

#print axioms Ghost.RecoveryRoundtrip.transfer
#print axioms Ghost.RecoveryRoundtrip.postValues
#print axioms Ghost.RecoveryRoundtrip.originKnown
#print axioms Ghost.RecoveryRoundtrip.oldAccount
#print axioms Ghost.RecoveryRoundtrip.oldValue
#print axioms Ghost.RecoveryRoundtrip.omittedValue
#print axioms Ghost.RecoveryRoundtrip.rowKeys
#print axioms Ghost.RecoveryRoundtrip.originals
