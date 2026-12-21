import CandidateBits

namespace Ghost.Expand
open Ghost.Hint

def full (d : Cells) (k : Nat) := ∀ i, 13 ≤ i → i < 13+k → d.data i = 1

variable {d : Cells} {n b : Int}

theorem allSet {k : Nat} (yes : full d k) :
    packed d.data 0 (13+k) = low d + 2^(13+k) - 8192 := by
  induction k with
  | zero => change low d = low d + 8192 - 8192; omega
  | succ k ih =>
    rw [Nat.add_succ,packed,ih (fun i lo hi => yes i lo (by omega)),
      yes (0+(13+k)) (by omega) (by omega),Int.one_mul,Int.pow_succ]
    omega

theorem gap (ok : Correct d n b) {k : Nat} (max : k ≤ 10) (no : ¬ full d k) :
    packed d.data 0 (13+k) < 2^(13+k) - 8192 := by
  induction k with
  | zero => exact False.elim (no fun _ _ _ => by omega)
  | succ k ih =>
    have bit := ok.bit (0+(13+k)) (by omega)
    rw [Nat.add_succ,packed,Int.pow_succ]
    rcases bit with off|on
    · rw [off,Int.zero_mul]
      have bound := width (r := d.data) (start := 0) (k := 13+k) (fun _ h => ok.bit _ (by omega))
      have room : (8192 : Int) ≤ 2^(13+k) := by
        rw [Int.pow_add]
        have x : 1 ≤ (2 : Int)^k := by
          have : 0 < (2:Int)^k := Int.pow_pos (by decide)
          omega
        change 8192 ≤ 8192 * (2:Int)^k
        omega
      omega
    · rw [on,Int.one_mul]
      have rest : ¬ full d k := by
        intro f
        apply no
        intro i lo hi
        by_cases last : i = 0+(13+k)
        · rw [last]; exact on
        exact f i lo (by omega)
      have prev := ih (by omega) rest
      omega

theorem cutoffExact (ok : Correct d n b) :
    top d 8 * d.nz = if value d < cutoff then 0 else 1 := by
  have high : top d 8 = 1 ↔ full d 10 := finalProduct ok
  rcases (partialProduct ok (by decide : 8 < 9)).1 with zero|one
  · have short := gap ok (Nat.le_refl 10) (by rw [← high]; omega)
    change value d < 8388608 - 8192 at short
    unfold cutoff
    rw [zero,Int.zero_mul,if_pos (by omega)]
  · have set := allSet (high.mp one)
    change value d = low d + 8388608 - 8192 at set
    have := lowRange ok
    rw [one,Int.one_mul,lowFlag ok]
    unfold cutoff
    split <;> split <;> omega

theorem takeWhileOpen (ok : Correct d n b) (binary : isBit b) :
    d.act = if value d < cutoff ∧ b = 0 then 1 else 0 := by
  have equation := ok.equations.send
  have fit := ok.fields.act
  rw [cutoffExact ok] at equation
  unfold inField at fit
  unfold modulus at fit equation
  rcases binary with e|e <;> rw [e] at equation ⊢ <;> split at equation <;> split <;> simp at equation <;> omega

theorem actionBit (ok : Correct d n b) (binary : isBit b) : isBit d.act := by
  rw [takeWhileOpen ok binary]
  unfold isBit
  split <;> omega

end Ghost.Expand

#print axioms Ghost.Expand.allSet
#print axioms Ghost.Expand.gap
#print axioms Ghost.Expand.cutoffExact
#print axioms Ghost.Expand.takeWhileOpen
#print axioms Ghost.Expand.actionBit
