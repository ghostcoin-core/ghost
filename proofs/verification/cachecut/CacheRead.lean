import CacheStop

namespace Ghost.CacheCut

-- A recursive read can finish a parent only after both child requests.
-- For leaves (k = 0) there is no lower cache. For an out-of-bounds child
-- the implementation returns a zero subtree without creating a slot.
def ReadyAt (c : Cache α) : Nat → Nat → Prop
  | 0, _ => True
  | k+1, i => ready (c k) i

def publish (c : Cache α) (k i : Nat) (a : α) : Cache α :=
  fun h => if h = k then (c h).put i a else c h

theorem childPresent {r : Row α} {i : Nat} (bound : i < r.length)
    (ok : ready r (parent i)) : r.slot i ≠ none := by
  have cases' : i = 2 * parent i ∨ i = 2 * parent i + 1 := by
    simp only [parentStep]; omega
  rcases cases' with even | odd
  · have h := ok.1 (by omega)
    rwa [← even] at h
  · have h := ok.2 (by omega)
    rwa [← odd] at h

-- Shared reads may fill a slot but cannot clear an earlier observation.
def Retains (before after : Cache α) :=
  ∀ k i a, (before k).slot i = some a → (after k).slot i = some a

theorem retainsRefl (c : Cache α) : Retains c c := fun _ _ _ h => h

theorem retainsTrans {a b c : Cache α} (h : Retains a b) (g : Retains b c) : Retains a c :=
  fun k i x someVal => g k i x (h k i x someVal)

theorem emptyEarlier {a b : Cache α} (h : Retains a b) {k i : Nat}
    (empty : (b k).slot i = none) : (a k).slot i = none := by
  cases old : (a k).slot i with
  | none => rfl
  | some v => rw [h k i v old] at empty; contradiction

theorem publishRetains {c : Cache α} {k i : Nat} (empty : (c k).slot i = none) (a : α) :
    Retains c (publish c k i a) := by
  intro level cell val old
  by_cases row : level = k
  · subst level
    by_cases same : cell = i
    · rw [same,empty] at old; contradiction
    · simp [publish,Row.put,same,old]
  · simp [publish,row,old]

theorem publishValid {c : Cache α} {d last : Nat} (v : Valid d last c)
    {k i : Nat} (atIndex : i ≤ index last k) (empty : (c k).slot i = none)
    (children : ReadyAt c k i) (a : α) : Valid d last (publish c k i a) := by
  refine ⟨fun h hh => ?_,fun h hh => ?_,?_⟩
  · rw [← v.width h hh]
    by_cases eq : h = k <;> simp [publish,eq,Row.put]
  · intro j out
    by_cases eq : h = k
    · subst h
      have width : (publish c k i a k).length = (c k).length := by simp [publish,Row.put]
      rw [width] at out
      have old := v.outside k hh j out
      rw [v.width k hh] at out
      have ne : j ≠ i := by omega
      simp [publish,Row.put,ne,old]
    · simp [publish,eq] at out ⊢
      exact v.outside h hh j out
  · intro h j upper inside absent
    have old := emptyEarlier (publishRetains empty a) absent
    by_cases row : h + 1 = k
    · subst k
      by_cases same : parent j = i
      · subst i
        have inBounds : j < (c h).length := by rw [v.width h (by omega)]; omega
        exact (childPresent inBounds children old).elim
      · simp [publish,Row.put,same,v.support h j upper inside old]
    · simp [publish,row,v.support h j upper inside old]

-- A clone samples individual locks, not an atomic snapshot. Its source
-- can advance between any two samples while holding the shared borrow.
abbrev Timeline (α : Type) := Nat → Cache α
abbrev Clock := Nat → Nat → Nat

def Shared (src : Timeline α) := ∀ t u, t ≤ u → Retains (src t) (src u)

def Ordered (d : Nat) (clock : Clock) :=
  ∀ k i, k+1 < d → parentFirst (clock (k+1) (parent i)) (clock k i)

def copied (src : Timeline α) (clock : Clock) : Cache α :=
  fun k => ⟨(src 0 k).length, fun i => (src (clock k i) k).slot i⟩

theorem cloneValid {src : Timeline α} {clock : Clock} {d last : Nat}
    (valid : ∀ t, Valid d last (src t)) (shared : Shared src) (order : Ordered d clock) :
    Valid d last (copied src clock) := by
  refine ⟨(valid 0).width,fun k hk => ?_,?_⟩
  · intro i out
    change (src 0 k).length ≤ i at out
    apply (valid (clock k i)).outside k hk i
    rw [(valid _).width _ hk,← (valid 0).width _ hk]
    exact out
  · intro k i top hi missing
    have earlier := emptyEarlier (shared _ _ (order k i top)) (k := k) (i := i) missing
    exact (valid _).support k i top hi earlier

theorem idleClone (c : Cache α) (clock : Clock) : copied (fun _ => c) clock = c := by
  funext k
  rfl

#print axioms childPresent
#print axioms retainsRefl
#print axioms retainsTrans
#print axioms emptyEarlier
#print axioms publishRetains
#print axioms publishValid
#print axioms cloneValid
#print axioms idleClone

end Ghost.CacheCut
