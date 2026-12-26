import RootIndex

namespace Ghost.RootBatch

open Ghost.Root (atBoundary saveFork walkHashes lookup probe first hits Answer)

/-- A reference is an identity in a fixed header store. Canonical hashes
    are separate observations and may change between reads. -/
structure Visit where
  ref : Nat
  height : Nat
  canonical : Nat
  hasRoot : Bool
  deriving DecidableEq, Repr

structure Cut where
  height : Nat
  saved : Nat
  side : Bool
  depth : Nat
  deriving DecidableEq, Repr

abbrev Headers := Nat → Nat

def walkUp (heap : Headers) (reuse : Bool) (seen : Bool) (d : Nat) :
    List Visit → Option Cut
  | [] => none
  | v :: vs =>
    if atBoundary v.canonical (heap v.ref) then
      some ⟨v.height,if reuse then saveFork v.canonical else heap v.ref,seen,d⟩
    else walkUp heap reuse (seen || v.hasRoot) (d+1) vs

theorem sameCut (heap : Headers) (seen : Bool) (d : Nat) (vs : List Visit) :
    walkUp heap true seen d vs = walkUp heap false seen d vs := by
  induction vs generalizing seen d with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : v.canonical = heap v.ref
    · simp [walkUp,atBoundary,h,saveFork]
    · simp [walkUp,atBoundary,h,ih]

theorem locateCut {heap : Headers} (side : List Visit) (boundary : Visit) (tail : List Visit)
    (off : ∀ v ∈ side, v.canonical ≠ heap v.ref)
    (on : boundary.canonical = heap boundary.ref) (seen : Bool) (d : Nat) :
    walkUp heap true seen d (side ++ boundary :: tail) =
      some ⟨boundary.height,heap boundary.ref,seen || (side.map Visit.hasRoot).any id,d+side.length⟩ := by
  induction side generalizing seen d with
  | nil => simp [walkUp,atBoundary,on,saveFork]
  | cons v vs ih =>
    have miss := off v (by simp)
    have rest : ∀ w ∈ vs, w.canonical ≠ heap w.ref := fun w h => off w (by simp [h])
    simp [walkUp,atBoundary,miss,ih rest,Bool.or_assoc,Nat.add_assoc,Nat.add_comm 1]

def cost (heap : Headers) : List Visit → Nat
  | [] => 0
  | v :: vs => 1 + if atBoundary v.canonical (heap v.ref) then 0 else cost heap vs

theorem observedHashes (heap : Headers) (seen : Bool) (d : Nat) (vs : List Visit) (cut : Cut)
    (ok : walkUp heap true seen d vs = some cut) :
    d + cost heap vs = walkHashes cut.depth ∧ cost heap vs ≤ vs.length := by
  induction vs generalizing d seen with
  | nil => cases ok
  | cons v vs ih =>
    simp only [walkUp] at ok
    split at ok
    · rename_i matchHere
      cases ok
      simp [walkHashes,cost,matchHere]
    · rename_i skip
      obtain ⟨count,bound⟩ := ih _ _ ok
      rw [cost,if_neg skip,List.length_cons]
      omega

#print axioms sameCut
#print axioms locateCut
#print axioms observedHashes

end Ghost.RootBatch
