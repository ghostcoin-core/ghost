import SyncRules

namespace Ghost.History

-- Hashes are opaque labels. Equality is used only at a specified height.
structure Block where
  number : Nat
  hash : Nat
  deriving DecidableEq, Repr

abbrev Branch := Nat → Nat
def block (x : Branch) (n : Nat) : Block := ⟨n, x n⟩

-- A checked header has one parent in this view of the database.
def Linked (parent : Block → Nat) (x : Branch) (a : Nat) : Prop :=
  ∀ n < a, parent (block x (n + 1)) = x n

def Shared (x y : Branch) (a b i : Nat) : Prop :=
  i ≤ a ∧ i ≤ b ∧ x i = y i

def Highest (x y : Branch) (a b f : Nat) : Prop :=
  Shared x y a b f ∧ ∀ i, Shared x y a b i → i ≤ f

inductive Meeting where
  | found (height : Nat)
  | stale
  | incoming
  | limit
  deriving DecidableEq, Repr

-- The fuel bounds the sum of cursor heights, never materialized in a Go word.
def search (x y : Branch) (read : Block → Bool) : Nat → Nat → Nat → Meeting
  | 0, _, _ => .limit
  | fuel + 1, a, b =>
    if block x a = block y b then
      if read (block x a) then .found a else .stale
    else if preferOld a b then
      if a = 0 then .stale
      else if read (block x a) then search x y read fuel (backHeight a) b else .stale
    else if read (block y b) then search x y read fuel a (backHeight b) else .incoming

def ancestor (x y : Branch) (read : Block → Bool) (a b : Nat) :=
  search x y read (a + b + 1) a b

def Verdict (x y : Branch) (read : Block → Bool) (a b : Nat) : Meeting → Prop
  | .found f => Highest x y a b f ∧ read (block x f) = true
  | .stale => (∀ i, ¬ Shared x y a b i) ∨ ∃ i ≤ a, read (block x i) = false
  | .incoming => ∃ i ≤ b, read (block y i) = false
  | .limit => False

private theorem widen {x y : Branch} {read : Block → Bool} {l r a b : Nat}
    (left : l ≤ a) (right : r ≤ b)
    (same : ∀ i, Shared x y a b i ↔ Shared x y l r i) (m : Meeting)
    (prior : Verdict x y read l r m) : Verdict x y read a b m := by
  cases m with
  | found f =>
    obtain ⟨⟨yes, maximal⟩, ok⟩ := prior
    exact ⟨⟨(same f).mpr yes, fun i h => maximal i ((same i).mp h)⟩, ok⟩
  | stale =>
    rcases prior with none | ⟨i, hi, gap⟩
    · exact Or.inl fun i h => none i ((same i).mp h)
    · exact Or.inr ⟨i, Nat.le_trans hi left, gap⟩
  | incoming =>
    obtain ⟨i, hi, gap⟩ := prior
    exact ⟨i, Nat.le_trans hi right, gap⟩
  | limit => exact prior

private theorem cursor {x y : Branch} {read : Block → Bool} {a b fuel : Nat}
    (budget : a + b < fuel) :
    Verdict x y read a b (search x y read fuel a b) := by
  induction fuel generalizing a b with
  | zero => omega
  | succ fuel ih =>
    rw [search]
    by_cases equal : block x a = block y b
    · rw [if_pos equal]
      have heights : a = b := congrArg Block.number equal
      subst b
      have labels : x a = y a := congrArg Block.hash equal
      cases ok : read (block x a) with
      | true => exact ⟨⟨⟨Nat.le_refl _, Nat.le_refl _, labels⟩, fun _ h => h.1⟩, ok⟩
      | false => exact Or.inr ⟨a, Nat.le_refl _, ok⟩
    rw [if_neg equal]
    have smaller (i : Nat) (hi : Shared x y a b i) (le : b ≤ a) : i < a := by
      obtain ⟨ha, hb, labels⟩ := hi
      apply Nat.lt_of_le_of_ne ha
      intro h
      have p : a = i := by omega
      have q : b = i := by omega
      exact equal (by simp [block, p, q, labels])
    by_cases old : b ≤ a
    · rw [if_pos (by simpa [preferOld] using old)]
      by_cases zero : a = 0
      · rw [if_pos zero]
        exact Or.inl fun i hi => by have := smaller i hi old; omega
      rw [if_neg zero]
      cases ok : read (block x a) with
      | false => exact Or.inr ⟨a, Nat.le_refl _, ok⟩
      | true =>
        apply widen (l := backHeight a) (r := b) (by unfold backHeight; omega) (Nat.le_refl _)
        · intro i
          constructor
          · intro h
            have := smaller i h old
            exact ⟨by unfold backHeight; omega, h.2⟩
          · rintro ⟨ha, rest⟩
            unfold backHeight at ha
            exact ⟨by omega, rest⟩
        · exact ih (by unfold backHeight; omega)
    · rw [if_neg (by simpa [preferOld] using old)]
      cases ok : read (block y b) with
      | false => exact ⟨b, Nat.le_refl _, ok⟩
      | true =>
        apply widen (l := a) (r := backHeight b) (Nat.le_refl _) (by unfold backHeight; omega)
        · intro i
          unfold Shared backHeight
          omega
        · exact ih (by unfold backHeight; omega)

-- A found height is maximal. Only a missing old link or disjoint branches
-- can cause a stale result here. Missing incoming links are a distinct exit.
theorem ancestorVerdict (x y : Branch) (read : Block → Bool) (a b : Nat) :
    Verdict x y read a b (ancestor x y read a b) := cursor (by omega)

theorem commonGenesis (x y : Branch) (read : Block → Bool) (a b : Nat)
    (genesis : x 0 = y 0) (old : ∀ i ≤ a, read (block x i) = true)
    (incoming : ∀ i ≤ b, read (block y i) = true) :
    ∃ f, ancestor x y read a b = .found f ∧ Highest x y a b f := by
  have ok := ancestorVerdict x y read a b
  cases e : ancestor x y read a b <;> rw [e] at ok
  · exact ⟨_, rfl, ok.1⟩
  · rcases ok with none | ⟨i, hi, gap⟩
    · exact False.elim (none 0 ⟨Nat.zero_le _, Nat.zero_le _, genesis⟩)
    · simp [old i hi] at gap
  · obtain ⟨i, hi, gap⟩ := ok
    simp [incoming i hi] at gap
  · exact False.elim ok

theorem incomingGap (x y : Branch) (read : Block → Bool) (a b : Nat)
    (higher : a < b) (gap : read (block y b) = false) :
    ancestor x y read a b = .incoming := by
  have ne : block x a ≠ block y b := fun e => Nat.ne_of_lt higher (congrArg Block.number e)
  simp [ancestor, search, ne, preferOld, Nat.not_le.mpr higher, gap]

theorem tieChecksOld (x y : Branch) (read : Block → Bool) (a : Nat)
    (gap : read (block x a) = false) :
    ancestor x y read a a = .stale := by
  simp [ancestor, search, preferOld, gap]

-- Descend only along verified links. Equality at the fork fixes all earlier labels.
theorem sameBelow {x y : Branch} {parent : Block → Nat} {a b f : Nat}
    (left : Linked parent x a) (right : Linked parent y b)
    (shared : Shared x y a b f) (i : Nat) (le : i ≤ f) : x i = y i := by
  obtain ⟨ha, hb, same⟩ := shared
  induction f generalizing i with
  | zero => simpa [Nat.eq_zero_of_le_zero le] using same
  | succ f ih =>
    by_cases e : i = f + 1
    · exact e.symm ▸ same
    have step : x f = y f := by
      rw [← left f (by omega), ← right f (by omega)]
      simp [block, same]
    exact ih i (by omega) (by omega) (by omega) step

end Ghost.History

#print axioms Ghost.History.ancestorVerdict
#print axioms Ghost.History.commonGenesis
#print axioms Ghost.History.incomingGap
#print axioms Ghost.History.tieChecksOld
#print axioms Ghost.History.sameBelow
