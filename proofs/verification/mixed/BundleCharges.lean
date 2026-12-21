import MixedMarks
import Decision

namespace Ghost.Mixed
open Spend

structure Post where
  markers : Store
  marker : Word

abbrev Body := Bundle.Payment Post
abbrev Attempts := Bundle.Trace Post

def billed (b : Body) : Hit := ⟨.bundled,b.post.marker⟩

/-- Each successful body executes the ordinary coin guard at the
    preceding retained state. A skipped body's writes are discarded. -/
inductive Applied (p : Slot) : Store → List Body → Prop where
  | done (s) : Applied p s []
  | pay {s b bs wrote} (mark : markSpent s (coin b.post.marker) = some wrote)
      (kept : used wrote p ≤ used b.post.markers p)
      (rest : Applied p b.post.markers bs) : Applied p s (b :: bs)

def project (pack : Bool) (beta : Nat) (s : Post) (xs : Attempts) : Store × List Hit :=
  match Bundle.decideBundle pack beta s xs with
  | .keep t => (t.markers,(Bundle.payments xs).map billed)
  | _ => (s.markers,[])

variable {p : Slot} {s : Post} {pack : Bool} {beta : Nat} {xs : Attempts}

theorem bodies {ps} (ok : Applied p s.markers ps) :
    Marks p s.markers (ps.map billed) (Bundle.retained s ps).markers := by
  generalize e : s.markers = store at ok
  induction ok generalizing s with
  | done => rw [←e]; exact idle _ _
  | @pay start b bs wrote guard kept _ ih =>
    subst start
    have first := charged (h := billed b) guard kept
    exact append (ys := bs.map billed) first (ih (s := b.post) rfl)

theorem accepted {t} (ok : Applied p s.markers (Bundle.payments xs))
    (decision : Bundle.decideBundle pack beta s xs = .keep t) :
    Marks p s.markers ((Bundle.payments xs).map billed) t.markers := by
  rw [(Bundle.retainedIff.mp decision).2.2.2]
  exact bodies ok

theorem discarded (failure : ∀ t, Bundle.decideBundle pack beta s xs ≠ .keep t) :
    project pack beta s xs = (s.markers,[]) := by
  unfold project
  split <;> first | rfl | exact False.elim (failure _ (by assumption))

theorem rollbackFatal (fatal : ¬ Bundle.harmless xs) (pack beta s) :
    project pack beta s xs = (s.markers,[]) := by
  simp [project,Bundle.invalidRollback fatal]

theorem rollbackShort (ok : Bundle.harmless xs) (pay : Bundle.payments xs ≠ [])
    (low : Bundle.burned beta (Bundle.payments xs) < beta * Bundle.reserve xs.length) (s) :
    project true beta s xs = (s.markers,[]) := by
  simp [project,Bundle.insufficient ok pay low]

theorem skipState (a b s : Post) (pack beta) (xs : Attempts) :
    project pack beta s (.skip a :: xs) = project pack beta s (.skip b :: xs) := by
  simp [project,Bundle.decideBundle,Bundle.scan,Bundle.payments]

theorem bundleMarks
    (valid : ∀ t, Bundle.decideBundle pack beta s xs = .keep t →
      Applied p s.markers (Bundle.payments xs)) :
    Marks p s.markers (project pack beta s xs).2 (project pack beta s xs).1 := by
  unfold project
  cases h : Bundle.decideBundle pack beta s xs with
  | structural | empty | short => exact idle _ _
  | keep t => exact accepted (valid t h) h

end Ghost.Mixed

#print axioms Ghost.Mixed.bodies
#print axioms Ghost.Mixed.accepted
#print axioms Ghost.Mixed.discarded
#print axioms Ghost.Mixed.rollbackFatal
#print axioms Ghost.Mixed.rollbackShort
#print axioms Ghost.Mixed.skipState
#print axioms Ghost.Mixed.bundleMarks
