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

theorem ordinaryCalls : compare VMStateful.ordinaryCalls ordinary := by decide +kernel
theorem storage : compare VMStateful.dirtySlots writes := by decide +kernel
theorem childFailure : compare VMStateful.childFailures childErrors := by decide +kernel
theorem parentFailure : compare VMStateful.parentFailures parentErrors := by decide +kernel
theorem reads : compare VMStateful.staticReads staticReads := by decide +kernel
theorem protection : compare VMStateful.staticWrites staticWrites := by decide +kernel
theorem control : compare VMStateful.controlFlow branches := by decide +kernel

theorem compiled : compare VMStateful.observed samples :=
  append (append (append (append (append (append ordinaryCalls storage) childFailure)
    parentFailure) reads) protection) control

end Ghost.VMRevisions

#print axioms Ghost.VMRevisions.append
#print axioms Ghost.VMRevisions.counts
#print axioms Ghost.VMRevisions.journals
#print axioms Ghost.VMRevisions.ordinaryCalls
#print axioms Ghost.VMRevisions.storage
#print axioms Ghost.VMRevisions.childFailure
#print axioms Ghost.VMRevisions.parentFailure
#print axioms Ghost.VMRevisions.reads
#print axioms Ghost.VMRevisions.protection
#print axioms Ghost.VMRevisions.control
#print axioms Ghost.VMRevisions.compiled
