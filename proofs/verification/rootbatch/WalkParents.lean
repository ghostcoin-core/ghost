import WalkDecision

namespace Ghost.RootBatch

open Ghost.Root (separateParents needsHashes)

/-- Once the walks have reached equal height, each remaining pair is
    tested before either branch is advanced. Both references use the same
    immutable header store, even when they denote separate copies. -/
abbrev PairPath := List (Nat × Nat)

def different (heap : Headers) (skip : Bool) (p : Nat × Nat) :=
  if skip then separateParents p.1 p.2 (heap p.1) (heap p.2)
  else decide (heap p.1 ≠ heap p.2)

theorem sameDifferent (heap : Headers) (p : Nat × Nat) :
    different heap true p = different heap false p := by
  obtain ⟨x,y⟩ := p
  by_cases h : x = y
  · simp [different,separateParents,needsHashes,h]
  · simp [different,separateParents,needsHashes,h]

def touchedParents (heap : Headers) (skip : Bool) (xs : PairPath) :=
  xs.takeWhile (different heap skip)

def metAt (heap : Headers) (skip : Bool) (xs : PairPath) :=
  xs.find? (fun p => !different heap skip p)

theorem sameTouch (heap : Headers) (xs : PairPath) :
    touchedParents heap true xs = touchedParents heap false xs := by
  rw [touchedParents,touchedParents,funext (sameDifferent heap)]

theorem sameMeeting (heap : Headers) (xs : PairPath) :
    metAt heap true xs = metAt heap false xs := by
  simp only [metAt,sameDifferent]

theorem sameEdits {α : Type} (heap : Headers) (xs : PairPath) (s : α)
    (change : α → Nat × Nat → Option α) :
    (touchedParents heap true xs).foldlM change s =
      (touchedParents heap false xs).foldlM change s := by
  rw [sameTouch]

def comparisons (heap : Headers) (skip : Bool) : PairPath → Nat
  | [] => 0
  | p :: ps =>
    let count := if skip && !needsHashes p.1 p.2 then 0 else 2
    count + if different heap skip p then comparisons heap skip ps else 0

theorem commonReference (heap : Headers) {p : Nat × Nat} (h : different heap true p = true) :
    needsHashes p.1 p.2 = true := by
  simp [different,separateParents] at h
  exact h.1

theorem pairedCost (heap : Headers) (xs : PairPath) :
    comparisons heap true xs +
      (if (metAt heap true xs).any (fun p => !needsHashes p.1 p.2) then 2 else 0) =
    comparisons heap false xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    cases d : different heap true p with
    | true =>
      have hash := commonReference heap d
      have prior := (sameDifferent heap p).symm.trans d
      simp [comparisons,d,prior,hash,metAt] at ih ⊢
      omega
    | false =>
      have prior := (sameDifferent heap p).symm.trans d
      cases h : needsHashes p.1 p.2 <;> simp [comparisons,metAt,d,prior,h]

#print axioms sameDifferent
#print axioms sameTouch
#print axioms sameMeeting
#print axioms sameEdits
#print axioms commonReference
#print axioms pairedCost

end Ghost.RootBatch
