import CandidateState

namespace Ghost.Expand
open Ghost.Hint

structure ValidRow (r p : Row) : Prop where
  field : ∀ i < 314, inField (r i)
  equations : RowEquations r p

variable {r p : Row}

theorem ValidRow.step (v : ValidRow r p) {j : Nat} (small : j < 8) :
    Correct (readAt r j) (index r j) (flag r j) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,v.equations.steps j small⟩
  all_goals
    intros
    simp only [top,readAt]
    exact v.field _ (by omega)

theorem firstRow (v : ValidRow r p) (first : p 4 = 1) :
    index r 0 = 0 ∧ flag r 0 = 0 := by
  have x := v.equations.startCount
  have b := v.equations.startDone
  rw [first,Int.one_mul] at x b
  have a := v.field 312 (by decide)
  have c := v.field 313 (by decide)
  unfold inField at a c
  unfold modulus at *
  rw [index,flag]
  omega

theorem lastRow (v : ValidRow r p) (last : p 5 = 1) :
    flag r 8 = 1 := by
  have x := v.equations.completed
  rw [last,Int.one_mul] at x
  have b : isBit (flag r 8) := bitRange (v.step (by decide : 7 < 8)).fields.after
    (v.step (by decide : 7 < 8)).equations.finished
  unfold isBit at b
  unfold modulus at x
  omega

theorem alongRow (v : ValidRow r p) (beginning : State (index r 0) (flag r 0))
    {j : Nat} (size : j ≤ 8) : State (index r j) (flag r j) := by
  induction j with
  | zero => exact beginning
  | succ j ih => exact nextState (v.step size) (ih (by omega))

theorem rowCountExact (v : ValidRow r p) (beginning : State (index r 0) (flag r 0)) :
    index r 8 % (modulus : Int) = index r 8 := by
  have bound := alongRow v beginning (Nat.le_refl _)
  exact Int.emod_eq_of_lt bound.1 (Int.lt_of_le_of_lt bound.2.1 (by decide))

theorem finishedRow (v : ValidRow r p) (beginning : State (index r 0) (flag r 0))
    (last : p 5 = 1) : index r 8 = 256 :=
  (alongRow v beginning (Nat.le_refl _)).doneIff.mp (lastRow v last)

theorem completedStaysDone (v : ValidRow r p) (closedIn : flag r 0 = 1)
    {j : Nat} (size : j ≤ 8) : flag r j = 1 ∧ index r j = index r 0 := by
  induction j with
  | zero => exact ⟨closedIn,rfl⟩
  | succ j ih =>
    have step := v.step size
    have prev := ih (by omega)
    rw [prev.1] at step
    exact ⟨(closed step).2,by rw [index.eq_2,(closed step).1,Int.add_zero,prev.2]⟩

theorem completedDoesNotSend (v : ValidRow r p) (closedIn : flag r 0 = 1)
    (j : Nat) (size : j < 8) : (candidateMessage r p j).2.2 = 0 := by
  have step := v.step size
  rw [(completedStaysDone v closedIn (by omega : j ≤ 8)).1] at step
  exact (closed step).1

def noMessages (r p : Row) :=
  (∀ j < 8, (candidateMessage r p j).2.2 = 0) ∧
  (∀ j < 3, (laneMessage r p j).2.2 = 0) ∧
  (beforeMessage r p).2.2.2 = 0 ∧ (afterMessage r p).2.2.2 = 0

theorem padded (v : ValidRow r p) (fixed : ∀ i < 11, p i = 0) (done : r 313 = 1) :
    noMessages r p :=
  ⟨completedDoesNotSend v done,fun _ _ => fixed 6 (by decide),
    fixed 9 (by decide),fixed 10 (by decide)⟩

end Ghost.Expand

#print axioms Ghost.Expand.ValidRow.step
#print axioms Ghost.Expand.firstRow
#print axioms Ghost.Expand.lastRow
#print axioms Ghost.Expand.alongRow
#print axioms Ghost.Expand.rowCountExact
#print axioms Ghost.Expand.finishedRow
#print axioms Ghost.Expand.completedStaysDone
#print axioms Ghost.Expand.completedDoesNotSend
#print axioms Ghost.Expand.padded
