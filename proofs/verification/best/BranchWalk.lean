import ActivePath

namespace Ghost.Best

structure Cut where
  keep : Nat
  newest : Path
  reads : Nat

def meet (n : Nat) : Cut := ⟨n+1,[],1⟩
def add (x : Id) (cut : Cut) : Cut :=
  ⟨cut.keep,x::cut.newest,cut.reads+1⟩

-- n is the distance from the pin. Zero is always a match on a
-- linked path. Count the final equality lookup at that height.
def walk (s : Store) (a : Path) : Nat → Id → Cut
  | 0,_ => meet 0
  | n+1,x =>
    if a[n+1]? = some x then meet (n+1)
    else add x (walk s a n (s.parent x))

def splice (old : Path) (c : Cut) := old.take c.keep ++ c.newest.reverse

structure Result (a b : Path) (n : Nat) (c : Cut) : Prop where
  pinned : 1 ≤ c.keep
  bounded : c.keep ≤ a.length
  common : a.take c.keep = b.take c.keep
  copied : splice a c = b.take (n+1)
  count : c.keep + c.newest.length = n+1
  probes : c.reads = c.newest.length + 1
  changed : ∀ i, c.keep ≤ i → i ≤ n → a[i]? ≠ b[i]?

variable {s : Store} {a b : Path} {n x : Nat} {c : Cut}

theorem matchHere (left : Linked s a) (right : Linked s b)
    (old : a[n]? = some x) (new : b[n]? = some x) : Result a b n (meet n) := by
  have h := sharedPast left right old new
  exact ⟨by simp [meet],inList old,h,by simpa only [splice,meet,List.reverse_nil,
    List.append_nil] using h,rfl,rfl,by simp only [meet]; intros; omega⟩

theorem missHere (prior : Result a b n c) (diff : a[n+1]? ≠ some x)
    (new : b[n+1]? = some x) : Result a b (n+1) (add x c) := by
  refine ⟨prior.pinned,prior.bounded,prior.common,?_,?_,?_,?_⟩
  · rw [readCell new,← prior.copied]
    simp only [splice,add,List.reverse_cons,List.append_assoc]
  · simp only [add,List.length_cons]
    have := prior.count
    omega
  · simp only [add,List.length_cons,prior.probes]
  · intro i lo hi
    by_cases eq : i = n+1
    · rw [eq,new]
      exact diff
    · exact prior.changed i lo (by omega)

theorem correctWalk (left : Linked s a) (right : Linked s b) (new : b[n]? = some x) :
    Result a b n (walk s a n x) := by
  induction n generalizing x with
  | zero =>
    have anchor : x = s.pin := Option.some.inj (new.symm.trans right.base)
    subst x
    exact matchHere left right left.base right.base
  | succ n ih =>
    rw [walk]
    split
    · exact matchHere left right (by assumption) new
    · exact missHere (ih (right.parent new)) (by assumption) new

def replacement (s : Store) (old next : Path) :=
  walk s old (next.length-1) (next.getLast?.getD s.pin)

theorem replaceResult (left : Linked s a) (right : Linked s b) :
    Result a b (b.length-1) (replacement s a b) := by
  obtain ⟨x,hx,_⟩ := tipCell right
  rw [replacement,List.getLast?_eq_getElem?,hx]
  exact correctWalk left right hx

theorem copiedWinner (left : Linked s a) (right : Linked s b) :
    splice a (replacement s a b) = b := by
  have lt := anchored right
  exact (replaceResult left right).copied.trans (List.take_of_length_le (by omega))

theorem exactCut (left : Linked s a) (right : Linked s b) :
    let part := replacement s a b
    1 ≤ part.keep ∧ part.keep ≤ min a.length b.length ∧
    part.reads = b.length - part.keep + 1 ∧ part.newest.length = b.length - part.keep := by
  have h := replaceResult left right
  have lt := anchored right
  obtain ⟨lo,hi,_,_,count,probes,_⟩ := h
  dsimp only
  omega

end Ghost.Best

#print axioms Ghost.Best.matchHere
#print axioms Ghost.Best.missHere
#print axioms Ghost.Best.correctWalk
#print axioms Ghost.Best.replaceResult
#print axioms Ghost.Best.copiedWinner
#print axioms Ghost.Best.exactCut
