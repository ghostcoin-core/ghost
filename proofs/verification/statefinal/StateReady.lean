import StateRules
import SlotBatch
import SlotFlush

namespace Ghost.StateFinal

-- Invariant after each transaction or root step. A revert may leave
-- physically dirty keys, but their values then equal the committed layer.
structure Well (a : Account) : Prop where
  good : All a.cleared a.cells
  settled : ∀ k, latest (a.cells k) = committed (a.cells k)
  quiet : a.waiting = false → ∀ k, committed (a.cells k) = (a.cells k).trie
  missing : a.live = false → book a.cells = zeroes
  hidden : a.live = false → ∀ k, (a.cells k).trie = 0

variable {a : Account} {c : Bool} {t : Table}

theorem freshWell (live : Bool) (disk : Key → Word) : Well (fresh live disk) := by
  refine ⟨fun k => ?_,fun _ => rfl,fun _ _ => rfl,?_,?_⟩
  · exact ⟨by simp [fresh],fun _ => rfl,by simp [fresh],by simp [fresh],.inl ⟨rfl,rfl,rfl⟩⟩
  · intro dead
    change live = false at dead
    subst live
    rfl
  · intro dead
    change live = false at dead
    subst live
    exact fun _ => rfl

theorem clearedGood (a : Account) : All true (clearedTable a) :=
  fun _ => ⟨by simp [clearedTable],fun _ => rfl,by simp [clearedTable],
    by simp [clearedTable],.inl ⟨rfl,rfl,rfl⟩⟩

theorem removed (a : Account) : Well (remove a) ∧ view (remove a) = ⟨false,zeroes⟩ :=
  ⟨⟨clearedGood a,fun _ => rfl,by simp [remove],fun _ => rfl,fun _ _ => rfl⟩,rfl⟩

theorem newObject (a : Account) :
    Well (reset a) ∧ (reset a).live = true ∧ book (reset a).cells = zeroes := by
  unfold reset
  split
  · exact ⟨⟨clearedGood a,fun _ => rfl,fun _ _ => rfl,by simp,by simp⟩,rfl,rfl⟩
  · exact ⟨freshWell _ _,rfl,rfl⟩

theorem preparation (h : Well a) (tx : Tx) :
    Well (opened a tx) ∧ (opened a tx).live = (openNeeded a tx || a.live) ∧
    book (opened a tx).cells = (if tx.create then zeroes else book a.cells) ∧
    ((opened a tx).live = false → tx.writes = []) := by
  have r := newObject a
  cases live : a.live <;> cases create : tx.create <;> cases ws : tx.writes <;>
    simp only [opened,openNeeded,create,live,ws,List.isEmpty,Bool.not_false,
      Bool.not_true,Bool.true_and,Bool.false_and,Bool.false_or,Bool.true_or,
      Bool.false_eq_true,↓reduceIte] <;> simp [r,h]
  exact (h.missing live).symm

theorem preserved (h : Well a) (r : Recovery a.cleared a.cells t) :
    Well {a with cells := t} ∧ view {a with cells := t} = view a := by
  refine ⟨⟨r.good,fun k => ?_,fun w k => ?_,fun dead => ?_,fun dead k => ?_⟩,?_⟩
  · change latest (t k) = committed (t k)
    exact (congrFun r.value k).trans ((h.settled k).trans (r.reach k).committed.symm)
  · exact (r.reach k).committed.trans ((h.quiet w k).trans (r.reach k).trie.symm)
  · exact r.value.trans (h.missing dead)
  · exact (r.reach k).trie.trans (h.hidden dead k)
  · simp [view,r.value]

theorem kept (live : a.live = true) (g : All a.cleared t) :
    Well {a with waiting := true,cells := fun k => nodeFinal (t k)} ∧
    view {a with waiting := true,cells := fun k => nodeFinal (t k)} = ⟨true,book t⟩ := by
  have value : book (fun k => nodeFinal (t k)) = book t :=
    funext fun k => (finalValue (t k)).2.1
  refine ⟨⟨fun k => finalGood (g k),fun k => ?_,by simp,by simp [live],by simp [live]⟩,?_⟩
  · exact (finalValue (t k)).2.1.trans (finalValue (t k)).1.symm
  · simp [view,value,live]

theorem quietBatch (source : Backend) (h : All c t) (xs : Writes) :
    (nodeBatch source c t xs).2.isEmpty = agrees (book t) xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    have result := write source h k v
    have entry := (writeExact source (h k) v).2.2.2.1
    by_cases same : book t k = v
    · have no : (nodeWrite source c t k v).2 = none := by
        simp [nodeWrite,entry,show latest (t k) = v from same]
      have value : book (nodeWrite source c t k v).1 = book t := by
        rw [result.value,← same,identical]
      simp only [nodeBatch,no,Option.toList_none,List.nil_append,ih result.good,value]
      simp [agrees,same]
    · have yes : (nodeWrite source c t k v).2 = some (k,book t k) := by
        simp [nodeWrite,entry,book,show latest (t k) ≠ v from same]
      simp [nodeBatch,yes,agrees,same]

end Ghost.StateFinal

#print axioms Ghost.StateFinal.freshWell
#print axioms Ghost.StateFinal.clearedGood
#print axioms Ghost.StateFinal.removed
#print axioms Ghost.StateFinal.newObject
#print axioms Ghost.StateFinal.preparation
#print axioms Ghost.StateFinal.preserved
#print axioms Ghost.StateFinal.kept
#print axioms Ghost.StateFinal.quietBatch
