import MatrixOutputs
import HintPacking

namespace Ghost.Expand
open Ghost.Hint

variable {d : Cells} {n b : Int} {s r t p : Row}

theorem decode (ok : Correct d n b) :
    value d = packed d.data 0 24 % 8388608 := by
  have range := candidateRange ok
  have step : packed d.data 0 24 = value d + d.data 23 * 8388608 := rfl
  rw [step,Int.add_mul_emod_self_right,Int.emod_eq_of_lt range.1 range.2]

def octet (d : Cells) (k : Nat) := packed d.data (8*k) 8

theorem maskedBytes (ok : Correct d n b) :
    value d = octet d 0 + 256 * octet d 1 + 65536 * (octet d 2 % 128) := by
  have small : 0 ≤ packed d.data 16 7 ∧ packed d.data 16 7 < 128 :=
    width (fun _ lt => ok.bit _ (by omega))
  have last : octet d 2 = packed d.data 16 7 + d.data 23 * 128 := rfl
  have split := packSplit d.data 0 16 7
  have first := packSplit d.data 0 8 8
  change value d = packed d.data 0 16 + packed d.data 16 7 * 65536 at split
  change packed d.data 0 16 = octet d 0 + octet d 1 * 256 at first
  rw [last,Int.add_mul_emod_self_right,Int.emod_eq_of_lt small.1 small.2,split,first]
  omega

theorem recoverBits {start k : Nat}
    (a : ∀ i < k, isBit (r (start+i))) (b : ∀ i < k, isBit (s (start+i)))
    (same : packed r start k = packed s start k) :
    ∀ i < k, r (start+i) = s (start+i) := by
  induction k with
  | zero => intro i h; omega
  | succ k ih =>
    have x := width (r := r) (start := start) (k := k) (fun i lt => a i (by omega))
    have y := width (r := s) (start := start) (k := k) (fun i lt => b i (by omega))
    rw [packed,packed] at same
    have last : r (start+k) = s (start+k) := by
      rcases a k (by omega) with u|u <;> rcases b k (by omega) with v|v <;>
        rw [u,v] at same ⊢ <;> simp only [Int.one_mul,Int.zero_mul] at same <;> omega
    rw [last] at same
    intro i lt
    by_cases final : i = k
    · subst i; exact last
    exact ih (fun j h => a j (by omega)) (fun j h => b j (by omega))
      (by omega) i (by omega)

theorem ValidRow.data (ok : ValidRow r p) (i : Nat) (size : i < 192) : isBit (r i) := by
  have bit := (ok.step (by omega : i/24 < 8)).bit (i%24) (by omega)
  simpa only [readAt,Nat.div_add_mod] using bit

theorem laneBounds (ok : ValidRow r p) {j k : Nat} (a : j < 3) (b : k < 4) :
    0 ≤ lanePart r j k ∧ lanePart r j k < 65536 :=
  width (fun _ lt => ok.data _ (by omega))

theorem sameInputs (a : ValidRow r p) (b : ValidRow s t)
    (same : ∀ j < 3, ∀ k < 4, lanePart r j k = lanePart s j k) :
    ∀ i < 192, r i = s i := by
  intro i lt
  have atPart := same (i/64) (by omega) (i%64/16) (by omega)
  have bit := recoverBits (r := r) (s := s) (start := 64*(i/64)+16*(i%64/16)) (k := 16)
    (fun _ h => a.data _ (by omega)) (fun _ h => b.data _ (by omega)) atPart (i%16) (by omega)
  rwa [show 64*(i/64)+16*(i%64/16)+i%16 = i by omega] at bit

theorem sameCandidates (a : ValidRow r p) (b : ValidRow s t)
    (same : ∀ j < 3, ∀ k < 4, lanePart r j k = lanePart s j k)
    (j : Nat) (pos : j < 8) : value (readAt r j) = value (readAt s j) :=
  localPack (fun _ h => sameInputs a b same _ (by omega))

end Ghost.Expand

#print axioms Ghost.Expand.decode
#print axioms Ghost.Expand.maskedBytes
#print axioms Ghost.Expand.recoverBits
#print axioms Ghost.Expand.ValidRow.data
#print axioms Ghost.Expand.laneBounds
#print axioms Ghost.Expand.sameInputs
#print axioms Ghost.Expand.sameCandidates
