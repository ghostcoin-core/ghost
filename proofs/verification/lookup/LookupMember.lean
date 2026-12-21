import LookupLow

namespace Ghost.Lookup
open Opening

def follows (ix : Index) (t p : Nat) (c : Cell) :=
  ix (p + 1) = some c ∧ c.key = key t p ∧ fits p

def more (t : Nat) (c : Cell) :=
  if tag c.next = t then some (pos c.next) else none

variable {ix : Index} {t p q : Nat} {c : Cell}

theorem member (h : follows ix t p c) : has ix t p :=
  ⟨h.2.2, c,h.1,h.2.1⟩

theorem existsMember (h : has ix t p) : ∃ c, follows ix t p c := by
  obtain ⟨fitsP,c,atP,k⟩ := h
  exact ⟨c,atP,k,fitsP⟩

theorem memberUnique {d} (a : follows ix t p c) (b : follows ix t p d) : c = d :=
  Option.some.inj (a.1.symm.trans b.1)

theorem nextEntry (hist : History ix) (valid : legalTag t) (h : follows ix t p c)
    (next : more t c = some q) :
    has ix t q ∧ p < q ∧ c.nextIndex = q + 1 := by
  unfold more at next
  split at next
  next same =>
    cases next
    obtain ⟨_,up,e⟩ := (linked hist).linked _ _ h.1
    rcases canonical hist e with z | v
    · rw [z.1] at same
      exact (Nat.ne_of_gt valid.1 same.symm).elim
    · have ok : has ix t (pos c.next) := by
        refine ⟨v.2.1,?_⟩
        rw [←v.2.2.2,←same,←v.2.2.1]
        exact e
      have lt : c.key < c.next := up.resolve_right fun eq => by
        rw [eq] at same
        exact Nat.ne_of_gt valid.1 same.symm
      rw [h.2.1,v.2.2.1,same,orderKey h.2.2 v.2.1] at lt
      exact ⟨ok, by omega, v.2.2.2⟩
  · contradiction

theorem firstLater (hist : History ix) (h : follows ix t p c)
    (later : has ix t q) (lt : p < q) : ∃ u, more t c = some u ∧ u ≤ q := by
  have bigger : c.key < key t q := by
    rw [h.2.1,orderKey h.2.2 later.1]
    exact Or.inr ⟨rfl,lt⟩
  obtain ⟨rise,bound,next⟩ := noOmission hist h.1 later.2 bigger
  have hi := tagMono bound
  have lo := tagMono (Nat.le_of_lt rise)
  rw [h.2.1,tagKey h.2.2] at lo
  rw [tagKey later.1] at hi
  have eq := Nat.le_antisymm hi lo
  rcases canonical hist next with z | v
  · have := z.1; omega
  rw [v.2.2.1,eq] at bound
  exact ⟨pos c.next,by simp [more,eq],by unfold key at bound; omega⟩

theorem adjacent {m} (hist : History ix) (h : follows ix t p c)
    (next : more t c = some q) (later : has ix t m) (lt : p < m) : q ≤ m := by
  obtain ⟨_,n,small⟩ := firstLater hist h later lt
  cases n.symm.trans next
  exact small

theorem last (hist : History ix) (valid : legalTag t) (h : follows ix t p c) :
    more t c = none ↔ ∀ q, has ix t q → q ≤ p := by
  constructor
  · intro done q matched
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨_,n,_⟩ := firstLater hist h matched lt
    rw [done] at n
    contradiction
  · intro all
    cases next : more t c with
    | none => rfl
    | some q =>
      obtain ⟨found,lt,_⟩ := nextEntry hist valid h next
      exact (Nat.not_lt_of_ge (all q found) lt).elim

end Ghost.Lookup

#print axioms Ghost.Lookup.member
#print axioms Ghost.Lookup.existsMember
#print axioms Ghost.Lookup.memberUnique
#print axioms Ghost.Lookup.nextEntry
#print axioms Ghost.Lookup.firstLater
#print axioms Ghost.Lookup.adjacent
#print axioms Ghost.Lookup.last
