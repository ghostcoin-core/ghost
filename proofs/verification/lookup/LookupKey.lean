import MarkerTrace

namespace Ghost.Lookup
open Opening

-- The node compares a 16-byte tag followed by its five-byte position
-- and eleven zero bytes. The wallet compares the pair directly.
def key (t p : Nat) := t * 2^128 + p * 2^88
def tag (x : Nat) := x / 2^128
def pos (x : Nat) := x % 2^128 / 2^88
def legalTag (t : Nat) := 0 < t ∧ t < 2^128
def fits (p : Nat) := p < 2^40 - 1

variable {t u p q i x y : Nat}

theorem tagKey (ok : fits p) : tag (key t p) = t := by
  unfold tag key
  unfold fits at ok
  omega

theorem posKey (ok : fits p) : pos (key t p) = p := by
  unfold pos key
  unfold fits at ok
  omega

theorem boundedKey (valid : legalTag t) (ok : fits p) : positive (key t p) := by
  unfold positive key
  unfold legalTag at valid
  unfold fits at ok
  omega

theorem orderKey (l : fits p) (r : fits q) :
    key t p < key u q ↔ t < u ∨ (t = u ∧ p < q) := by
  unfold key
  unfold fits at l r
  omega

theorem separates (l : fits p) (r : fits q) :
    key t p = key u q ↔ t = u ∧ p = q := by
  unfold key
  unfold fits at l r
  omega

theorem orderTag (lt : tag x < tag y) : x < y := by
  unfold tag at lt
  omega

theorem tagMono (h : x ≤ y) : tag x ≤ tag y := Nat.div_le_div_right h

theorem destination (h : fits p) : 0 < p + 1 ∧ p + 1 < 2^40 := by
  unfold fits at h
  omega

end Ghost.Lookup

#print axioms Ghost.Lookup.tagKey
#print axioms Ghost.Lookup.posKey
#print axioms Ghost.Lookup.boundedKey
#print axioms Ghost.Lookup.orderKey
#print axioms Ghost.Lookup.separates
#print axioms Ghost.Lookup.orderTag
#print axioms Ghost.Lookup.tagMono
#print axioms Ghost.Lookup.destination
