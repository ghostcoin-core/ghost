import Selection

namespace Ghost.Best

-- An admission event records an already held parent route and one
-- additional header. Rejected or already held headers do not enter
-- this history. The store abstracts the immutable entries of the map.
structure Event where
  parent : Path
  id : Id

def process (s : Store) : Path → List Event → Path
  | a,[] => a
  | a,e::es => process s (admit s a e.parent e.id).active es

def Valid (s : Store) (es : List Event) :=
  ∀ e ∈ es, Child s e.parent e.id

variable {s : Store} {a : Path} {es : List Event}

theorem appendRun (s : Store) (a : Path) (es fs : List Event) :
    process s a (es++fs) = process s (process s a es) fs := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => exact ih _

theorem retainedLinks (link : Linked s a) (ok : Valid s es) : Linked s (process s a es) := by
  induction es generalizing a with
  | nil => exact link
  | cons e es ih =>
    have h := (complete link (ok e (by simp))).1
    exact ih h (fun y mem => ok y (List.mem_cons_of_mem _ mem))

theorem allBelow (link : Linked s a) (ok : Valid s es) (w : Nat) :
    score s (process s a es) ≤ w ↔ score s a ≤ w ∧ ∀ e ∈ es, s.work e.id ≤ w := by
  induction es generalizing a with
  | nil => simp [process]
  | cons e es ih =>
    obtain ⟨h,eq⟩ := complete link (ok e (by simp))
    rw [process,ih h (fun y mem => ok y (List.mem_cons_of_mem _ mem)),eq]
    simp [Nat.max_le,and_assoc]

theorem mostWork (link : Linked s a) (ok : Valid s es) :
    score s a ≤ score s (process s a es) ∧
    ∀ e ∈ es, s.work e.id ≤ score s (process s a es) :=
  (allBelow link ok _).mp (Nat.le_refl _)

theorem neverInvented (link : Linked s a) (ok : Valid s es) :
    process s a es = a ∨ ∃ e ∈ es, process s a es = e.parent ++ [e.id] := by
  induction es generalizing a with
  | nil => exact Or.inl rfl
  | cons e es ih =>
    have child := ok e (by simp)
    have now := ih (complete link child).1 (fun y mem => ok y (List.mem_cons_of_mem _ mem))
    rw [process]
    rcases now with first | ⟨y,hy,later⟩
    · rw [first,winner link child]
      split
      · exact Or.inr ⟨e,by simp,rfl⟩
      · exact Or.inl rfl
    · exact Or.inr ⟨y,List.mem_cons_of_mem _ hy,later⟩

theorem keepsTies (s : Store) (a : Path) (es : List Event)
    (ties : ∀ e ∈ es, s.work e.id ≤ score s a) : process s a es = a := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h := ties e (by simp)
    rw [process,(stays h e.parent).1]
    exact ih (fun y mem => ties y (List.mem_cons_of_mem _ mem))

theorem firstHeaviest (link : Linked s a) (ok : Valid s es)
    {e : Event} {rest : List Event}
    (accept : Child s e.parent e.id)
    (newMax : score s a < s.work e.id) (prior : ∀ y ∈ es, s.work y.id < s.work e.id)
    (later : ∀ y ∈ rest, s.work y.id ≤ s.work e.id) :
    process s a (es ++ e::rest) = e.parent ++ [e.id] := by
  have pre := (allBelow link ok (s.work e.id - 1)).mpr
    ⟨by omega,fun y mem => by have h := prior y mem; omega⟩
  have high : score s (process s a es) < s.work e.id := by omega
  rw [appendRun,process,winner (retainedLinks link ok) accept,if_pos high]
  exact keepsTies s (e.parent ++ [e.id]) rest (by rw [scoreChild]; exact later)

end Ghost.Best

#print axioms Ghost.Best.appendRun
#print axioms Ghost.Best.retainedLinks
#print axioms Ghost.Best.allBelow
#print axioms Ghost.Best.mostWork
#print axioms Ghost.Best.neverInvented
#print axioms Ghost.Best.keepsTies
#print axioms Ghost.Best.firstHeaviest
