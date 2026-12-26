import ValueProjection
import TotalFrame

namespace Ghost.ValueFlow

open Ghost.AccountJournal (writes nodeWrite)
open Ghost.TotalWords (Posting execute)

-- Pull the writes to disjoint fields out of the same ordered tape.
def moneyOps : List Op → List AccountJournal.Op
  | [] => []
  | .add a n :: ps => .add a n :: moneyOps ps
  | .sub a n :: ps => .sub a n :: moneyOps ps
  | .post _ :: ps => moneyOps ps

def storedOps : List Op → List Posting
  | [] => []
  | .add _ _ :: ps | .sub _ _ :: ps => storedOps ps
  | .post p :: ps => p :: storedOps ps

theorem separate (m : Machine) (ps : List Op) :
    run m ps = (execute m.totals (storedOps ps)).map
      (fun t => Machine.mk (writes m.accounts (moneyOps ps)) t) := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    rw [run,interpret]
    cases p with
    | add a n => exact ih {m with accounts := nodeWrite m.accounts (.add a n)}
    | sub a n => exact ih {m with accounts := nodeWrite m.accounts (.sub a n)}
    | post p =>
      rw [write,storedOps,execute]
      cases TotalWords.action m.totals p with
      | none => rfl
      | some e => exact ih {m with totals := some e}

variable {m t : Machine} {ps qs : List Op}

theorem fields (h : run m ps = some t) :
    writes m.accounts (moneyOps ps) = t.accounts ∧ execute m.totals (storedOps ps) = some t.totals := by
  rw [separate] at h
  obtain ⟨_,ok,e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact ⟨rfl,ok⟩

theorem onlyCountersFail (m : Machine) (ps : List Op) :
    run m ps = none ↔ execute m.totals (storedOps ps) = none := by
  rw [separate,Option.map_eq_none_iff]

theorem totalsFrame (h : run m ps = some t) : TotalWords.frame m.totals t.totals :=
  TotalWords.programFrame _ _ _ (fields h).2

theorem persists (h : run m ps = some t) (init : TotalWords.protectedStore m.totals) :
    TotalWords.protectedStore t.totals :=
  TotalWords.afterProgram _ _ _ init (fields h).2

theorem cleanup (h : run m ps = some t) (init : TotalWords.protectedStore m.totals)
    (eligible : Bool) : observe {t with totals := TotalWords.cleaned t.totals eligible} = observe t := by
  simp only [observe,TotalWords.afterCleanup t.totals eligible (persists h init)]

theorem moneyAppend (ps qs : List Op) :
    moneyOps (ps ++ qs) = moneyOps ps ++ moneyOps qs := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [moneyOps,ih]

theorem storedAppend (ps qs : List Op) :
    storedOps (ps ++ qs) = storedOps ps ++ storedOps qs := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [storedOps,ih]

#print axioms separate
#print axioms fields
#print axioms onlyCountersFail
#print axioms totalsFrame
#print axioms persists
#print axioms cleanup
#print axioms moneyAppend
#print axioms storedAppend

end Ghost.ValueFlow
