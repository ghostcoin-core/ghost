import LookupHistory

namespace Ghost.Lookup
open Opening

def has (ix : Index) (t p : Nat) := fits p ∧ Links.Entry ix (p+1) (key t p)

def low (t : Nat) (c : Cell) :=
  tag c.key < t ∧ (tag c.next = 0 ∨ t ≤ tag c.next)

def first (ix : Index) (t p : Nat) := has ix t p ∧ ∀ q, has ix t q → p ≤ q

variable {ix : Index} {i t p q : Nat} {c : Cell}

theorem existsLow (hist : History ix) (valid : legalTag t) :
    ∃ i c, ix i = some c ∧ low t c := by
  induction hist with
  | start => exact ⟨0,_,rfl,valid.1,Or.inl rfl⟩
  | @put ix lo u p old _ _ fitsP step ih =>
    obtain ⟨i,c,e,left,right⟩ := ih
    have notFresh : i ≠ p+1 := by
      intro eq
      rw [eq,step.fresh] at e
      contradiction
    by_cases same : i = lo
    · subst i
      rw [step.before] at e
      cases e
      by_cases below : u < t
      · refine ⟨p+1,⟨key u p,old.next,old.nextIndex,0⟩,by simp [insertCell],?_,right⟩
        change tag (key u p) < t
        rw [tagKey fitsP]; exact below
      · refine ⟨lo,{old with next := key u p, nextIndex := p+1},
          by simp [insertCell,notFresh],left,Or.inr ?_⟩
        exact (tagKey fitsP).symm ▸ Nat.le_of_not_gt below
    · exact ⟨i,c,by simp [insertCell,same,notFresh,e],left,right⟩

theorem ifPresent (hist : History ix) (e : ix i = some c) (lo : low t c)
    (visible : has ix t p) : tag c.next = t ∧ pos c.next ≤ p := by
  have after : c.key < key t p := orderTag (by rw [tagKey visible.1]; exact lo.1)
  obtain ⟨up,le,next⟩ := noOmission hist e visible.2 after
  have left : t ≤ tag c.next := lo.2.resolve_left
    (fun h => (Nat.ne_of_gt (Nat.zero_lt_of_lt up)) ((zeroLink hist e).mp h).1)
  have right := tagMono le
  rw [tagKey visible.1] at right
  have eq := Nat.le_antisymm right left
  rcases canonical hist next with ending | v
  · have := ending.1; omega
  rw [v.2.2.1,eq] at le
  exact ⟨eq,by unfold key at le; omega⟩

theorem firstExact (hist : History ix) (e : ix i = some c) (lo : low t c)
    (valid : legalTag t) (same : tag c.next = t) :
    first ix t (pos c.next) ∧ c.nextIndex = pos c.next + 1 := by
  have next := ((linked hist).linked i c e).2.2
  rcases canonical hist next with ending | v
  · have z : t = 0 := by rw [←same,ending.1];rfl
    exact (Nat.ne_of_gt valid.1 z).elim
  · have h : has ix t (pos c.next) := by
      refine ⟨v.2.1,?_⟩
      rw [← v.2.2.2, ← same, ← v.2.2.1]
      exact next
    exact ⟨⟨h,fun _ hp => (ifPresent hist e lo hp).2⟩,v.2.2.2⟩

theorem absent (hist : History ix) (e : ix i = some c) (lo : low t c) (valid : legalTag t) :
    tag c.next ≠ t ↔ ¬ ∃ p, has ix t p := by
  constructor
  · rintro diff ⟨p,hp⟩
    exact diff (ifPresent hist e lo hp).1
  · intro missing same
    exact missing ⟨_,(firstExact hist e lo valid same).1.1⟩

theorem answer (hist : History ix) (e : ix i = some c) (lo : low t c) (valid : legalTag t) :
    (tag c.next = t ∧ pos c.next = p) ↔ first ix t p := by
  constructor
  · rintro ⟨same,rfl⟩
    exact (firstExact hist e lo valid same).1
  · intro h
    have next := ifPresent hist e lo h.1
    exact ⟨next.1,Nat.le_antisymm next.2 (h.2 _ (firstExact hist e lo valid next.1).1.1)⟩

end Ghost.Lookup

#print axioms Ghost.Lookup.existsLow
#print axioms Ghost.Lookup.ifPresent
#print axioms Ghost.Lookup.firstExact
#print axioms Ghost.Lookup.absent
#print axioms Ghost.Lookup.answer
