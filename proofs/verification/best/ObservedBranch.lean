import IndexedRoutes

namespace Ghost.Best

-- Finite checks for the store and its concrete paths, so that replay
-- examples witness the premises of the general theorems.
def matching (s : Store) (a : Path) (i : Nat) :=
  let x := a[i]?.getD s.pin
  decide (s.number x = s.start+i) &&
    (i == 0 || a[i-1]? == some (s.parent x))

def checked (s : Store) (a : Path) :=
  a[0]? == some s.pin && (List.range a.length).all (matching s a)

theorem atPosition {s : Store} {a : Path} {i x : Nat}
    (all : checked s a = true) (ok : a[i]? = some x) :
    s.number x = s.start+i ∧ (i = 0 ∨ a[i-1]? = some (s.parent x)) := by
  have good := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp all).2 i
    (List.mem_range.mpr (inList ok))
  simpa only [matching,ok,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq] using good

theorem links {s : Store} {a : Path} (h : checked s a = true) : Linked s a := by
  refine ⟨eq_of_beq (Bool.and_eq_true _ _ |>.mp h).1,fun ok => (atPosition h ok).1,?_⟩
  intro i x ok
  exact (atPosition h ok).2.resolve_left (Nat.succ_ne_zero _)

structure Observation where
  old : Path
  prior : Path
  id : Id
  best : Path
  step : Change
  delta : Nat
  counts : List (Option Nat)

def checks (s : Store) (r : Observation) : Bool :=
  let outcome := admit s r.old r.prior r.id
  checked s r.old && checked s r.prior &&
    checked s (r.prior ++ [r.id]) &&
    decide (score s r.prior < s.work r.id) &&
    decide (s.work r.id = score s r.prior + r.delta) &&
    (outcome.active == r.best) && (decide (outcome.change = r.step)) &&
    (List.range (r.id+1)).map (confirms s outcome.active) == r.counts

theorem rowValid {s r} (pass : checks s r = true) :
    Linked s r.old ∧ Child s r.prior r.id ∧
    (admit s r.old r.prior r.id).active = r.best ∧
    (admit s r.old r.prior r.id).change = r.step ∧
    (List.range (r.id+1)).map (confirms s r.best) = r.counts := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨left,prior⟩,full⟩,heavier⟩,_⟩,eq⟩,step⟩,counts⟩ := pass
  have before := links prior
  have both := links full
  have lt := anchored before
  have final := appendHead r.prior r.id
  have number := both.number final
  rw [eq] at counts
  refine ⟨links left,⟨before,?_,?_,heavier⟩,eq,step,counts⟩
  · have last : (r.prior++[r.id])[r.prior.length-1+1]? = some r.id := by
      rw [Nat.sub_add_cancel lt]
      exact final
    have same := both.parent last
    rw [List.getElem?_append_left (by omega : r.prior.length-1 < r.prior.length)] at same
    rw [List.getLast?_eq_getElem?]
    exact same
  · rw [number,height]
    omega

end Ghost.Best

#print axioms Ghost.Best.atPosition
#print axioms Ghost.Best.links
#print axioms Ghost.Best.rowValid
