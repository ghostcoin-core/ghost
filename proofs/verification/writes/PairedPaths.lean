import Std

namespace Ghost.Writes.Paired

-- Go bits.Len64, on the natural values of the two bounded positions.
def bitLength (x : Nat) := if x = 0 then 0 else x.log2 + 1
def fork (a b : Nat) := bitLength (a ^^^ b)

theorem lengthLe (x d : Nat) : bitLength x ≤ d ↔ x < 2^d := by
  unfold bitLength
  split
  · subst x
    exact iff_of_true (Nat.zero_le _) (Nat.two_pow_pos _)
  · next ne => exact Nat.log2_lt ne

theorem xorZero (a b : Nat) : (a ^^^ b) = 0 ↔ a = b := by
  constructor
  · intro h
    have eq := congrArg (fun x => a ^^^ x) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using eq.symm
  · rintro rfl
    exact Nat.xor_self _

theorem samePosition (a b l : Nat) :
    fork a b ≤ l ↔ a >>> l = b >>> l := by
  rw [fork, lengthLe, ← xorZero (a >>> l), ← Nat.shiftRight_xor_distrib,
    Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  have := Nat.two_pow_pos l
  omega

theorem within {a b d : Nat} (ha : a < 2^d) (hb : b < 2^d) :
    fork a b ≤ d := by
  exact (lengthLe _ _).mpr (Nat.xor_lt_two_pow ha hb)

theorem siblingDistinct (p : Nat) : p ^^^ 1 ≠ p := by
  intro h
  have e := congrArg (fun q => p ^^^ q) h
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at e
  contradiction

-- Values are opaque. Resolve implements the default for an empty storage
-- word. The combiner takes the level, position, current hash and sibling.
structure Rules (α : Type) where
  resolve : Nat → Nat → α → α
  combine : Nat → Nat → α → α → α

abbrev Slots (α : Type) := Nat → Nat → α
variable {α : Type} (r : Rules α) (db : Slots α)

def parent (l p : Nat) (v : α) :=
  r.combine l p v (r.resolve l (p ^^^ 1) (db l (p ^^^ 1)))

-- A single path over a stable input, before any other path is written.
def path (a : Nat) (x : α) : Nat → α
  | 0 => x
  | l+1 => parent r db l (a >>> l) (path a x l)

-- Read a previously planned path over the backing storage.
def overlay (a : Nat) (vs : Nat → α) (l p : Nat) :=
  if p = a >>> l then vs l else db l p

-- The second sequential update sees the entire first path. The paired
-- implementation has only published the low branch below the fork.
def partialOverlay (a b : Nat) (vs : Nat → α) (l p : Nat) :=
  if l < fork a b then overlay db a vs l p else db l p

-- The two calculations in the first loop advance together. In the last
-- iteration, the added path reads the newly planned low sibling and the
-- low accumulator stops. Subsequent iterations only advance the added path.
def paired (a b : Nat) (x y : α) : Nat → α × α
  | 0 => (x, y)
  | l+1 =>
    let (lo, cur) := paired a b x y l
    let base := partialOverlay db a b (fun _ => lo)
    (if l+1 < fork a b then parent r db l (a >>> l) lo else lo,
     parent r base l (b >>> l) cur)

theorem lowerValue (a b : Nat) (x y : α) {l : Nat} (before : l < fork a b) :
    (paired r db a b x y l).1 = path r db a x l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [paired, if_pos before, ih (by omega), path]

theorem sharedRead (a b l : Nat) (vs : Nat → α) (h : fork a b ≤ l) :
    overlay db a vs l ((b >>> l) ^^^ 1) = db l ((b >>> l) ^^^ 1) := by
  rw [overlay, (samePosition a b l).mp h, if_neg (siblingDistinct _)]

theorem addedValue (a b : Nat) (x y : α) (l : Nat) :
    (paired r db a b x y l).2 =
      path r (overlay db a (path r db a x)) b y l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [paired, path, ih, parent, partialOverlay]
    by_cases h : l < fork a b
    · simp only [if_pos h, lowerValue r db a b x y h, overlay]
    · rw [if_neg h, sharedRead db a b _ _ (by omega)]

-- The second loop reads the same nodes as an independent single path
-- on all shared levels. The two calls at a level cannot change each
-- other's sibling below the fork.
theorem belowFork (a b l : Nat) (vs : Nat → α) (h : l+1 < fork a b) :
    overlay db a vs l ((b >>> l) ^^^ 1) = db l ((b >>> l) ^^^ 1) := by
  apply if_neg
  intro eq
  have e := congrArg (fun p : Nat => p >>> 1) eq
  simp only [Nat.shiftRight_xor_distrib, show 1 >>> 1 = (0 : Nat) by rfl,
    Nat.xor_zero, ← Nat.shiftRight_add] at e
  exact Nat.not_le_of_lt h ((samePosition a b _).mpr e.symm)

end Ghost.Writes.Paired

#print axioms Ghost.Writes.Paired.lengthLe
#print axioms Ghost.Writes.Paired.xorZero
#print axioms Ghost.Writes.Paired.samePosition
#print axioms Ghost.Writes.Paired.within
#print axioms Ghost.Writes.Paired.siblingDistinct
#print axioms Ghost.Writes.Paired.lowerValue
#print axioms Ghost.Writes.Paired.sharedRead
#print axioms Ghost.Writes.Paired.addedValue
#print axioms Ghost.Writes.Paired.belowFork
