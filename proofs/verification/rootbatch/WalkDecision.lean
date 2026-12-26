import RootWalk

namespace Ghost.RootBatch

open Ghost.Root (lookup probe first hits Answer nodeDecision)

-- A missing second head or missing final observation cannot agree.
-- The fields are independent, including the two canonical rereads.
structure Reply where
  head : Nat × Nat
  before : Nat
  firstHeight : Option Nat
  readOK : Bool
  headerOK : Bool
  again : Option (Nat × Nat)
  headAfter : Option Nat
  forkAfter : Option Nat
  deriving DecidableEq, Repr

def stableAt (r : Reply) (cut : Cut) : Bool :=
  r.again == some r.head && r.headAfter == some r.head.2 && r.forkAfter == some cut.saved

def conclude (r : Reply) (cut : Cut) : Answer :=
  lookup cut.side r.firstHeight cut.height (decide (cut.height ≤ r.head.1))
    r.readOK r.headerOK (stableAt r cut)

def consult (r : Reply) (heap : Headers) (reuse : Bool) (vs : List Visit) : Answer :=
  if r.before ≠ r.head.2 then .unavailable else
    match walkUp heap reuse false 0 vs with
    | none => .fault
    | some cut => conclude r cut

theorem sameAnswer (r : Reply) (heap : Headers) (vs : List Visit) :
    consult r heap true vs = consult r heap false vs := by
  simp only [consult,sameCut]

theorem sameFallback (r : Reply) (heap : Headers) (vs : List Visit) (walk : Bool) :
    nodeDecision walk (consult r heap true vs) = nodeDecision walk (consult r heap false vs) := by
  rw [sameAnswer]

theorem admissionReads {r : Reply} {c : Cut} (ok : conclude r c = .accept) :
    c.height ≤ r.head.1 ∧ r.readOK = true ∧
    (probe c.side r.firstHeight c.height = true → r.headerOK = true) ∧
    r.again = some r.head ∧ r.headAfter = some r.head.2 ∧ r.forkAfter = some c.saved := by
  simp only [conclude,lookup] at ok
  split at ok
  · contradiction
  next ready =>
    split at ok
    · contradiction
    next read =>
      split at ok
      · contradiction
      next entry =>
        split at ok
        · contradiction
        next stable =>
          simp [stableAt] at stable
          simp at ready read entry
          exact ⟨ready,read,entry,stable.1.1,stable.1.2,stable.2⟩

theorem requiresMatch {r : Reply} {heap : Headers} {vs : List Visit}
    (ok : consult r heap true vs = .accept) :
    r.before = r.head.2 ∧ ∃ cut, walkUp heap true false 0 vs = some cut ∧
      r.again = some r.head ∧ r.headAfter = some r.head.2 ∧ r.forkAfter = some cut.saved := by
  unfold consult at ok
  split at ok
  · contradiction
  next h =>
    cases c : walkUp heap true false 0 vs with
    | none => simp [c] at ok
    | some cut =>
      simp only [c] at ok
      exact ⟨(by simpa using h),cut,rfl,(admissionReads ok).2.2.2⟩

theorem rereadFork (r : Reply) {c : Cut} (changed : r.forkAfter ≠ some c.saved) :
    conclude r c ≠ .accept := fun h => changed (admissionReads h).2.2.2.2.2

theorem rereadHead (r : Reply) (c : Cut) (changed : r.headAfter ≠ some r.head.2) :
    conclude r c ≠ .accept := fun h => changed (admissionReads h).2.2.2.2.1

theorem rereadIndex (r : Reply) (c : Cut) (changed : r.again ≠ some r.head) :
    conclude r c ≠ .accept := fun h => changed (admissionReads h).2.2.2.1

theorem sideObservation (vs : List Visit) :
    (vs.map Visit.hasRoot).any id = hits (vs.map Visit.hasRoot) := by
  apply Bool.eq_iff_iff.mpr
  simp [hits,Ghost.Root.firstHit]

theorem acceptedExactly (r : Reply) {heap : Headers} (side : List Visit) (boundary : Visit)
    (tail : List Visit) (off : ∀ v ∈ side, v.canonical ≠ heap v.ref)
    (on : boundary.canonical = heap boundary.ref)
    (stem indexed : List Bool) (base : 0 < stem.length)
    (height : boundary.height = stem.length - 1) (ready : boundary.height ≤ r.head.1)
    (index : r.firstHeight = first 0 (stem ++ indexed))
    (before : r.before = r.head.2) (read : r.readOK = true) (verified : r.headerOK = true)
    (steady : r.again = some r.head) (head : r.headAfter = some r.head.2)
    (fork : r.forkAfter = some boundary.canonical) :
    consult r heap true (side ++ boundary :: tail) = .accept ↔
      true ∈ stem ++ side.map Visit.hasRoot := by
  have ok := locateCut side boundary tail off on false 0
  simp only [sideObservation,Bool.false_or,Nat.zero_add] at ok
  rw [on] at fork
  rw [height] at ready
  simp only [consult,before,ne_eq,not_true_eq_false,if_false,ok,conclude,stableAt,
    steady,head,fork,beq_self_eq_true,Bool.and_self,decide_eq_true ready,index,read,verified,height]
  exact Ghost.Root.eligible _ _ _ base

#print axioms sameAnswer
#print axioms sameFallback
#print axioms admissionReads
#print axioms requiresMatch
#print axioms rereadFork
#print axioms rereadHead
#print axioms rereadIndex
#print axioms sideObservation
#print axioms acceptedExactly

end Ghost.RootBatch
