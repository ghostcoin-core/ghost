import SlotReads

namespace Ghost.StateFinal

def All (c : Bool) (t : Table) := ∀ k, Good c (t k)

def Reach (t u : Table) := ∀ k, Stable (t k) (u k)

variable {c : Bool} {t u a : Table} {k : Key} {v : Word}

theorem Reach.refl (t : Table) : Reach t t := fun _ => .refl _

theorem Reach.trans (x : Reach t u) (y : Reach u a) : Reach t a :=
  fun i => (x i).trans (y i)

theorem oneKey {s : Slot} (h : All c t) (g : Good c s) (r : Stable (t k) s)
    (value : latest s = v) :
    All c (put t k s) ∧ Reach t (put t k s) ∧ book (put t k s) = put (book t) k v := by
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases e : i = k
    · simpa [put,e] using g
    · simpa [put,e] using h i
  · intro i
    by_cases e : i = k
    · simpa [put,e] using r
    · simpa [put,e] using Stable.refl (t i)
  · funext i
    by_cases e : i = k <;> simp [put,book,e,value]

theorem overwrite (f : Key → Word) (k : Key) (v w : Word) :
    put (put f k v) k w = put f k w := by
  funext i
  by_cases e : i = k <;> simp [put,e]

theorem identical (f : Key → Word) (k : Key) : put f k (f k) = f := by
  funext i
  by_cases e : i = k <;> simp [put,e]

structure StepOK (c : Bool) (t : Table) (k : Key) (v : Word)
    (u : Table) (entry : Option (Key × Word)) : Prop where
  good : All c u
  reach : Reach t u
  value : book u = put (book t) k v
  record : (entry = none ∧ book u = book t) ∨
    (entry = some (k,book t k) ∧ (u k).dirty = some v)

theorem write (source : Backend) (h : All c t) (k : Key) (v : Word) :
    let change := nodeWrite source c t k v
    StepOK c t k v change.1 change.2 := by
  obtain ⟨g,r,x,entry,d⟩ := writeExact source (h k) v
  obtain ⟨good,reach,value⟩ := oneKey h g r x
  refine ⟨good,reach,value,?_⟩
  by_cases equal : latest (t k) = v
  · left
    refine ⟨by simp [nodeWrite,entry,equal],?_⟩
    change book (put t k (nodeSet source c (t k) v).next) = book t
    rw [value,← equal]
    exact identical (book t) k
  · right
    have dirty := d (by simp [entry,equal])
    simp [nodeWrite,entry,equal,book,put,dirty]

structure BatchOK (c : Bool) (t : Table) (xs : Writes) (u : Table) (entries : Writes) : Prop where
  good : All c u
  reach : Reach t u
  value : book u = patch (book t) xs
  noLog : entries = [] → book u = book t

theorem batch (source : Backend) (h : All c t) (xs : Writes) :
    let result := nodeBatch source c t xs
    BatchOK c t xs result.1 result.2 := by
  induction xs generalizing t with
  | nil => exact ⟨h,.refl _,rfl,fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    have a := write source h k v
    have b := ih a.good
    refine ⟨b.good,a.reach.trans b.reach,b.value.trans ?_,?_⟩
    · rw [a.value]
      rfl
    · simp only [nodeBatch,List.append_eq_nil_iff]
      intro empty
      refine (b.noLog empty.2).trans ?_
      rcases a.record with ⟨_,same⟩|⟨entry,_⟩
      · exact same
      · simp [entry] at empty

structure Recovery (c : Bool) (t u : Table) : Prop where
  good : All c u
  reach : Reach t u
  value : book u = book t

theorem undoStep {entry : Option (Key × Word)}
    (step : StepOK c t k v u entry) (tail : Recovery c u a) :
    Recovery c t (nodeRevert a entry.toList) := by
  have r := step.reach.trans tail.reach
  rcases step.record with ⟨none,same⟩|⟨saved,dirty⟩
  · rw [none]
    exact ⟨tail.good,r,tail.value.trans same⟩
  · rw [saved]
    have g := tail.good k
    have ok := g.dirty ((tail.reach k).dirty (by simp [dirty]))
    obtain ⟨g',r',v'⟩ := putGood g ok (book t k)
    obtain ⟨good,reach,value⟩ := oneKey tail.good g' r' v'
    refine ⟨good,r.trans reach,value.trans ?_⟩
    rw [tail.value,step.value,overwrite,identical]

-- A reverted list can leave a warmed cache or a dirty old value. Every
-- slot's latest value and committed layer agree with the earlier table.
theorem revertBatch (source : Backend) (h : All c t) (xs : Writes) :
    let result := nodeBatch source c t xs
    Recovery c t (nodeRevert result.1 result.2) := by
  induction xs generalizing t with
  | nil => exact ⟨h,.refl _,rfl⟩
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    have a := write source h k v
    simp only [nodeBatch,nodeRevert,List.foldr_append]
    exact undoStep a (ih a.good)

theorem unrelated (base : Key → Word) (xs : Writes) (k : Key)
    (untouched : ∀ x ∈ xs, x.1 ≠ k) : patch base xs k = base k := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    have different := untouched x (by simp)
    change patch (put base x.1 x.2) xs k = base k
    rw [ih _ (fun y yes => untouched y (by simp [yes]))]
    simp [put,Ne.symm different]

theorem lastWins (base : Key → Word) (xs : Writes) (k : Key) (v : Word) :
    patch base (xs ++ [(k,v)]) k = v := by
  simp [patch,List.foldl_append,put]

end Ghost.StateFinal

#print axioms Ghost.StateFinal.Reach.refl
#print axioms Ghost.StateFinal.Reach.trans
#print axioms Ghost.StateFinal.oneKey
#print axioms Ghost.StateFinal.overwrite
#print axioms Ghost.StateFinal.identical
#print axioms Ghost.StateFinal.write
#print axioms Ghost.StateFinal.batch
#print axioms Ghost.StateFinal.undoStep
#print axioms Ghost.StateFinal.revertBatch
#print axioms Ghost.StateFinal.unrelated
#print axioms Ghost.StateFinal.lastWins
