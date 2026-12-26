import SlotRules

namespace Ghost.StateFinal

theorem Stable.refl (s : Slot) : Stable s s := ⟨rfl,rfl,rfl,id,rfl,rfl⟩

theorem Stable.trans {s t u : Slot} (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.base.trans a.base,b.trie.trans a.trie,b.pending.trans a.pending,
    fun h => b.dirty (a.dirty h),b.staged.trans a.staged,b.first.trans a.first⟩

theorem Stable.committed {s t : Slot} (h : Stable s t) :
    Ghost.StateFinal.committed t = Ghost.StateFinal.committed s := by
  simp [Ghost.StateFinal.committed,h.pending,h.trie]

structure ReadOK (cleared : Bool) (s : Slot) (r : Read) (v : Word) : Prop where
  value : r.value = v
  state : Good cleared r.cell
  prepared : ready r.cell
  stable : Stable s r.cell
  dirty : r.cell.dirty = s.dirty

variable {cleared : Bool} {s : Slot}

theorem cachedOrigin (h : Good cleared s) (v : Word) (hit : s.origin = some v) :
    ready s := by simp [ready,hit,h.same _ hit]

theorem warmed (h : Good cleared s) (src : Route) :
    ReadOK cleared s ⟨s.trie,src,{s with origin := some s.trie}⟩ s.trie := by
  refine ⟨rfl,?_,rfl,⟨rfl,rfl,rfl,id,rfl,rfl⟩,rfl⟩
  exact ⟨by simp,by simp,fun _ => rfl,fun _ => rfl,h.tracked⟩

theorem committedRead (source : Backend) (h : Good cleared s) :
    ReadOK cleared s (nodeCommitted source cleared s) (committed s) := by
  cases p : s.pending with
  | some v =>
    simp only [nodeCommitted,p,committed,Option.getD_some]
    exact ⟨rfl,h,h.pending (by simp [p]),.refl _,rfl⟩
  | none =>
    cases origin : s.origin with
    | some v =>
      simp only [nodeCommitted,p,origin,committed,Option.getD_none]
      exact ⟨h.same v origin,h,cachedOrigin h v origin,.refl _,rfl⟩
    | none =>
      have same := h.cold origin
      cases cleared with
      | true =>
        have zero : s.trie = 0 := same
        simp only [nodeCommitted,p,origin,if_true,committed,Option.getD_none]
        exact ⟨zero.symm,h,by simp [ready,origin,zero],.refl _,rfl⟩
      | false =>
        have base : s.trie = s.base := same
        simp only [nodeCommitted,p,origin,committed,Option.getD_none]
        cases source <;> first
          | simpa [p,← base] using (warmed h .trie)
          | simpa [p,← base] using (warmed h .snapshot)

theorem latestRead (source : Backend) (h : Good cleared s) :
    ReadOK cleared s (nodeGet source cleared s) (latest s) := by
  cases dirty : s.dirty with
  | none =>
    simp only [nodeGet,dirty,latest,Option.getD_none]
    exact committedRead source h
  | some v =>
    simp only [nodeGet,dirty,latest,Option.getD_some]
    exact ⟨rfl,h,h.dirty (by simp [dirty]),.refl _,rfl⟩

-- A live pending zero and a cached zero both stop the search. A fresh
-- replacement with neither key must ignore its predecessor's database.
theorem readOrder (source : Backend) (cleared : Bool) (s : Slot) :
    ((nodeGet source cleared s).route = .dirty ↔ s.dirty ≠ none) ∧
    ((nodeCommitted source cleared s).route = .pending ↔ s.pending ≠ none) ∧
    ((nodeCommitted source cleared s).route = .cached ↔ s.pending = none ∧ s.origin ≠ none) ∧
    ((nodeCommitted source cleared s).route = .cleared ↔
      s.pending = none ∧ s.origin = none ∧ cleared = true) := by
  cases dirty : s.dirty <;> cases p : s.pending <;> cases o : s.origin <;>
    simp [nodeGet,nodeCommitted,dirty,p,o] <;> split <;> simp_all <;> split <;> simp_all

theorem coldRead (source : Backend) (s : Slot) (p : s.pending = none) (o : s.origin = none) :
    nodeCommitted source false s =
      if source = .snapshot then ⟨s.base,.snapshot,{s with origin := some s.base}⟩
      else ⟨s.trie,.trie,{s with origin := some s.trie}⟩ := by
  simp [nodeCommitted,p,o]

theorem putGood (h : Good cleared s) (ok : ready s) (v : Word) :
    Good cleared (nodePut s v) ∧ Stable s (nodePut s v) ∧ latest (nodePut s v) = v :=
  ⟨⟨h.same,h.cold,h.pending,fun _ => ok,h.tracked⟩,⟨rfl,rfl,rfl,by simp [nodePut],rfl,rfl⟩,rfl⟩

theorem writeExact (source : Backend) (h : Good cleared s) (v : Word) :
    let ch := nodeSet source cleared s v
    Good cleared ch.next ∧ Stable s ch.next ∧ latest ch.next = v ∧
    ch.previous = (if latest s = v then none else some (latest s)) ∧
    (ch.previous ≠ none → ch.next.dirty = some v) := by
  obtain ⟨value,state,ok,stable,dirty⟩ := latestRead source h
  simp only [nodeSet,value]
  split
  next same =>
    refine ⟨state,stable,?_,rfl,by simp⟩
    rw [← same]
    unfold latest
    rw [dirty,stable.committed]
  next =>
    obtain ⟨good,next,exactValue⟩ := putGood state ok v
    exact ⟨good,stable.trans next,exactValue,rfl,fun _ => rfl⟩

end Ghost.StateFinal

#print axioms Ghost.StateFinal.Stable.refl
#print axioms Ghost.StateFinal.Stable.trans
#print axioms Ghost.StateFinal.Stable.committed
#print axioms Ghost.StateFinal.cachedOrigin
#print axioms Ghost.StateFinal.warmed
#print axioms Ghost.StateFinal.committedRead
#print axioms Ghost.StateFinal.latestRead
#print axioms Ghost.StateFinal.readOrder
#print axioms Ghost.StateFinal.coldRead
#print axioms Ghost.StateFinal.putGood
#print axioms Ghost.StateFinal.writeExact
