import HintCorrect

namespace Ghost.Hint

theorem packSplit (r : Row) (s a b : Nat) :
    packed r s (a+b) = packed r s a + packed r (s+a) b * 2^a := by
  induction b with
  | zero => simp [packed]
  | succ b ih =>
    rw [Nat.add_succ,packed,ih,packed,Int.add_mul,Int.add_assoc,
      Nat.add_assoc,Int.mul_assoc (r _),← Int.pow_add,Nat.add_comm b a]

theorem localPack {r s : Row} {i j k : Nat}
    (agree : ∀ l < k, r (i+l) = s (j+l)) : packed r i k = packed s j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [packed,packed,ih (fun l lt => agree l (by omega)),agree k (by omega)]

theorem resultAt (r : Row) (j : Nat) :
    packed (resultBits r) (6*j) 6 = packed (lane r j) 70 6 := by
  apply localPack
  intro i h
  unfold resultBits lane
  congr 1
  omega

def rebuild (r : Row) (size : Nat) : Nat → Int
  | 0 => 0
  | k+1 => rebuild r size k + packed r (size*k) size * 2^(size*k)

theorem byGroup (r : Row) (size k : Nat) :
    packed r 0 (size*k) = rebuild r size k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,packSplit,Nat.zero_add,ih,rebuild]

def word (r : Row) := limb r 0 + limb r 1 * 65536 + limb r 2 * 4294967296

theorem fromLimbs (r : Row) : word r = packed (resultBits r) 0 48 := by
  rw [show 48 = (16 : Nat)*3 from rfl,byGroup]
  change _ = 0 + limb r 0 * 1 + limb r 1 * 65536 + limb r 2 * 4294967296
  rw [Int.mul_one,Int.zero_add]
  rfl

structure RowMatches (r w h : Row) : Prop where
  live : ∀ j < 8, Valid (lane r j)
  range : ∀ j < 8, 0 ≤ w j ∧ w j ≤ q - 1 + half
  sent : ∀ j < 8, incoming (read (lane r j)) % (modulus : Int) = w j
  chosen : ∀ j < 8, lane r j 68 = h j

def expected (w h : Row) : Nat → Int
  | 0 => 0
  | k+1 => expected w h k + useHint (h k) (w k) * 2^(6*k)

def total (h : Row) : Nat → Int
  | 0 => 0
  | k+1 => total h k + h k

variable {r w h : Row} {k : Nat}

theorem oneLane (ok : RowMatches r w h) (size : k < 8) :
    packed (resultBits r) (6*k) 6 = useHint (h k) (w k) := by
  rw [resultAt,matchesNative (ok.live k size) (ok.range k size).1 (ok.range k size).2
    (ok.sent k size),ok.chosen k size]

theorem selectedBits (ok : RowMatches r w h) (size : k ≤ 8) :
    rebuild (resultBits r) 6 k = expected w h k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rebuild,ih (by omega),oneLane ok size,expected]

theorem allResults (ok : RowMatches r w h) : word r = expected w h 8 := by
  rw [fromLimbs,show 48 = (6 : Nat)*8 from rfl,byGroup,selectedBits ok (by decide)]

theorem chosenBit (ok : RowMatches r w h) (size : k < 8) : isBit (h k) := by
  rw [← ok.chosen k size]
  exact (ok.live k size).fields.hint

theorem howMany (ok : RowMatches r w h) (size : k ≤ 8) :
    bitCount r k = total h k ∧ 0 ≤ total h k ∧ total h k ≤ k := by
  induction k with
  | zero => simp [bitCount,total]
  | succ k ih =>
    have := ih (by omega)
    have bit := chosenBit ok size
    unfold isBit at bit
    have value : r (82*k+68) = h k := ok.chosen k size
    rw [bitCount,value,total]
    omega

theorem streamBits (ok : RowMatches r w h) (size : k < 48) :
    isBit (resultBits r k) := by
  have eq : resultBits r k = lane r (k/6) (70+k%6) := by simp [resultBits,lane,Nat.add_assoc]
  rw [eq]
  exact (ok.live (k/6) (by omega)).bit (by omega) (by omega) (by omega)

theorem limbFits (ok : RowMatches r w h) (size : k < 3) :
    0 ≤ limb r k ∧ limb r k < 65536 :=
  width (fun _ bound => streamBits ok (by omega))

theorem packedFits (ok : RowMatches r w h) :
    0 ≤ word r ∧ word r < 281474976710656 := by
  rw [fromLimbs]
  exact width (fun _ bound => streamBits ok (by omega))

end Ghost.Hint

#print axioms Ghost.Hint.packSplit
#print axioms Ghost.Hint.localPack
#print axioms Ghost.Hint.resultAt
#print axioms Ghost.Hint.byGroup
#print axioms Ghost.Hint.fromLimbs
#print axioms Ghost.Hint.oneLane
#print axioms Ghost.Hint.selectedBits
#print axioms Ghost.Hint.allResults
#print axioms Ghost.Hint.chosenBit
#print axioms Ghost.Hint.howMany
#print axioms Ghost.Hint.streamBits
#print axioms Ghost.Hint.limbFits
#print axioms Ghost.Hint.packedFits
