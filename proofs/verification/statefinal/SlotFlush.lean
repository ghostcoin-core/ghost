import SlotReads

namespace Ghost.StateFinal

variable {c : Bool} {s : Slot}

theorem finalGood (h : Good c s) : Good c (nodeFinal s) := by
  cases d : s.dirty with
  | none => simpa [nodeFinal,d] using h
  | some v =>
    simp only [nodeFinal,d]
    exact ⟨h.same,h.cold,fun _ => h.dirty (by simp [d]),by simp,h.tracked⟩

theorem finalValue (s : Slot) :
    committed (nodeFinal s) = latest s ∧ latest (nodeFinal s) = latest s ∧
    (nodeFinal s).dirty = none ∧ (nodeFinal s).pending = s.dirty.or s.pending ∧
    (nodeFinal s).trie = s.trie ∧ (nodeFinal s).base = s.base ∧
    (nodeFinal s).origin = s.origin ∧ (nodeFinal s).staged = s.staged ∧
    (nodeFinal s).first = s.first := by
  cases d : s.dirty <;> simp [nodeFinal,d,latest,committed,Option.or]

theorem finalIdempotent (s : Slot) : nodeFinal (nodeFinal s) = nodeFinal s := by
  cases d : s.dirty <;> simp [nodeFinal,d]

theorem updateFinal (s : Slot) : nodeUpdate (nodeFinal s) = nodeUpdate s := by
  simp only [nodeUpdate, finalIdempotent]

theorem firstValue (h : Good c s) :
    (if s.first.isSome then s.first else some s.trie) = some (start c s) := by
  rcases h.tracked with ⟨a,_,b⟩|⟨a,_⟩ <;> simp_all

def effect (old new : Word) : Update :=
  if new = old then .skip else if new = 0 then .remove else .store new

structure Flushed (c : Bool) (s t : Slot) (op : Update) : Prop where
  good : Good c t
  base : t.base = s.base
  trie : t.trie = latest s
  dirty : t.dirty = none
  pending : t.pending = none
  action : op = effect s.trie (latest s)
  staged : t.staged = if latest s = s.trie then s.staged else some (latest s)
  first : t.first = if latest s = s.trie then s.first else some (start c s)

theorem pendingFlush (h : Good c s) (clean : s.dirty = none) :
    Flushed c s (nodeUpdate s).1 (nodeUpdate s).2 := by
  have final : nodeFinal s = s := by simp [nodeFinal,clean]
  cases p : s.pending with
  | none =>
    simp only [nodeUpdate, final,p]
    refine ⟨h,rfl,?_,clean,p,?_,?_,?_⟩ <;> simp [latest,committed,clean,p,effect]
  | some v =>
    have prepared : s.origin.getD 0 = s.trie := h.pending (by simp [p])
    have value : latest s = v := by simp [latest,clean,committed,p]
    simp only [nodeUpdate, final,p,prepared,firstValue h]
    by_cases equal : v = s.trie
    · simp only [equal, ↓reduceIte]
      refine ⟨⟨h.same,h.cold,by simp,h.dirty,h.tracked⟩,rfl,?_,clean,rfl,?_,?_,?_⟩ <;>
        simp [value,equal,effect]
    · simp only [if_neg equal]
      refine ⟨⟨by simp,by simp,by simp,fun _ => rfl,Or.inr ⟨rfl,rfl⟩⟩,rfl,?_,clean,rfl,?_,?_,?_⟩ <;>
        simp [value,equal,effect]

theorem flush (h : Good c s) :
    Flushed c s (nodeUpdate s).1 (nodeUpdate s).2 := by
  have f := pendingFlush (finalGood h) (finalValue s).2.2.1
  rw [updateFinal] at f
  obtain ⟨_,value,_,_,trie,base,_,staged,first⟩ := finalValue s
  obtain ⟨g,b,t,d,p,a,u,v⟩ := f
  exact ⟨g,b.trans base,t.trans value,d,p,by simpa [value,trie] using a,
    by simpa [value,trie,staged] using u,by simpa [value,trie,first,start,base] using v⟩

theorem flushRead (h : Good c s) (source : Backend) :
    let t := (nodeUpdate s).1
    (nodeGet source c t).value = latest s ∧ (nodeCommitted source c t).value = latest s := by
  have f := flush h
  simp [ (latestRead source f.good).value, (committedRead source f.good).value,
    latest,committed,f.pending,f.dirty,f.trie]

theorem flushAgain (h : Good c s) :
    nodeUpdate (nodeUpdate s).1 = ((nodeUpdate s).1,.skip) := by
  have f := flush h
  generalize ht : (nodeUpdate s).1 = t at *
  simp [nodeUpdate,nodeFinal,f.dirty,f.pending]

end Ghost.StateFinal

#print axioms Ghost.StateFinal.finalGood
#print axioms Ghost.StateFinal.finalValue
#print axioms Ghost.StateFinal.finalIdempotent
#print axioms Ghost.StateFinal.updateFinal
#print axioms Ghost.StateFinal.firstValue
#print axioms Ghost.StateFinal.pendingFlush
#print axioms Ghost.StateFinal.flush
#print axioms Ghost.StateFinal.flushRead
#print axioms Ghost.StateFinal.flushAgain
