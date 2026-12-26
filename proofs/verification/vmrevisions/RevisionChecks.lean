import RevisionObserved
import StatefulObserved

namespace Ghost.VMRevisions

open Ghost.VMStateful (Trial)

theorem append {ts us : List Trial} {xs ys : List (String × Series)}
    (first : compare ts xs) (last : compare us ys) : compare (ts ++ us) (xs ++ ys) := by
  induction ts generalizing xs with
  | nil =>
    cases xs with
    | nil => exact last
    | cons => contradiction
  | cons t ts ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp first
      exact Bool.and_eq_true_iff.mpr ⟨head,ih rest⟩

-- Put both original predicates in each kernel reduction. Splitting a
-- group limits the number of live traces without assuming its length.
theorem checkedSegments (ts : List Trial) (ss : List (String × Series)) (n : Nat)
    (front : (ts.take n).all VMStateful.check ∧ compare (ts.take n) (ss.take n))
    (back : (ts.drop n).all VMStateful.check ∧ compare (ts.drop n) (ss.drop n)) :
    ts.all VMStateful.check ∧ compare ts ss := by
  constructor
  · rw [← List.take_append_drop n ts,List.all_append,front.1,back.1]
    rfl
  · simpa only [List.take_append_drop] using append front.2 back.2

theorem counts : samples.length = 56 ∧
    (samples.filter (fun x => x.2.charged.entries.length = 8)).length = 39 ∧
    (samples.filter (fun x => x.2.charged.entries.length = 6)).length = 17 ∧
    (samples.filter (fun x => x.2.charged.entries.length < x.2.entering.entries.length)).length = 31 ∧
    (samples.filter (fun x => x.2.attempted.ids != x.2.returned.ids)).length = 26 ∧
    (samples.filter (fun x => x.2.finishing.ids != x.2.final.ids)).length = 9 := by decide +kernel

theorem journals :
    (samples.map (fun x => x.2.attempted.entries.length)).sum = 650 ∧
    (samples.map (fun x => x.2.finishing.entries.length)).sum = 649 ∧
    (samples.map (fun x => x.2.final.entries.length)).sum = 557 := by decide +kernel

theorem ordinaryCallsPair :
    VMStateful.ordinaryCalls.all VMStateful.check ∧ compare VMStateful.ordinaryCalls ordinary :=
  checkedSegments VMStateful.ordinaryCalls ordinary 4 (by decide +kernel) (by decide +kernel)

theorem storagePair :
    VMStateful.dirtySlots.all VMStateful.check ∧ compare VMStateful.dirtySlots writes :=
  checkedSegments VMStateful.dirtySlots writes 4 (by decide +kernel) (by decide +kernel)

theorem childFailurePair :
    VMStateful.childFailures.all VMStateful.check ∧ compare VMStateful.childFailures childErrors :=
  checkedSegments VMStateful.childFailures childErrors 4 (by decide +kernel) (by decide +kernel)

theorem parentFailurePair :
    VMStateful.parentFailures.all VMStateful.check ∧ compare VMStateful.parentFailures parentErrors :=
  checkedSegments VMStateful.parentFailures parentErrors 4 (by decide +kernel) (by decide +kernel)

theorem readsPair :
    VMStateful.staticReads.all VMStateful.check ∧ compare VMStateful.staticReads staticReads :=
  checkedSegments VMStateful.staticReads staticReads 4 (by decide +kernel) (by decide +kernel)

theorem protectionPair :
    VMStateful.staticWrites.all VMStateful.check ∧ compare VMStateful.staticWrites staticWrites :=
  checkedSegments VMStateful.staticWrites staticWrites 4 (by decide +kernel) (by decide +kernel)

theorem controlPair :
    VMStateful.controlFlow.all VMStateful.check ∧ compare VMStateful.controlFlow branches :=
  checkedSegments VMStateful.controlFlow branches 4 (by decide +kernel) (by decide +kernel)

theorem executions : VMStateful.observed.all VMStateful.check := by
  simp only [VMStateful.observed,List.all_append,ordinaryCallsPair.1,storagePair.1,childFailurePair.1,
    parentFailurePair.1,readsPair.1,protectionPair.1,controlPair.1]
  rfl

theorem ordinaryCalls : compare VMStateful.ordinaryCalls ordinary := ordinaryCallsPair.2
theorem storage : compare VMStateful.dirtySlots writes := storagePair.2
theorem childFailure : compare VMStateful.childFailures childErrors := childFailurePair.2
theorem parentFailure : compare VMStateful.parentFailures parentErrors := parentFailurePair.2
theorem reads : compare VMStateful.staticReads staticReads := readsPair.2
theorem protection : compare VMStateful.staticWrites staticWrites := protectionPair.2
theorem control : compare VMStateful.controlFlow branches := controlPair.2

theorem compiled : compare VMStateful.observed samples :=
  append (append (append (append (append (append ordinaryCalls storage) childFailure)
    parentFailure) reads) protection) control

end Ghost.VMRevisions

#print axioms Ghost.VMRevisions.append
#print axioms Ghost.VMRevisions.checkedSegments
#print axioms Ghost.VMRevisions.counts
#print axioms Ghost.VMRevisions.journals
#print axioms Ghost.VMRevisions.ordinaryCallsPair
#print axioms Ghost.VMRevisions.storagePair
#print axioms Ghost.VMRevisions.childFailurePair
#print axioms Ghost.VMRevisions.parentFailurePair
#print axioms Ghost.VMRevisions.readsPair
#print axioms Ghost.VMRevisions.protectionPair
#print axioms Ghost.VMRevisions.controlPair
#print axioms Ghost.VMRevisions.executions
#print axioms Ghost.VMRevisions.ordinaryCalls
#print axioms Ghost.VMRevisions.storage
#print axioms Ghost.VMRevisions.childFailure
#print axioms Ghost.VMRevisions.parentFailure
#print axioms Ghost.VMRevisions.reads
#print axioms Ghost.VMRevisions.protection
#print axioms Ghost.VMRevisions.control
#print axioms Ghost.VMRevisions.compiled
