import BitRoute

namespace Ghost.Bits

-- The starting bit and width let the recursive call visit higher bits first.
def join (v : Row) (i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (2 * join v (i+1) k + v i) % modulus

variable {v : Row} {n k i : Nat}

theorem expand (n i k : Nat) :
    n / 2^i % 2^(k+1) = 2 * (n / 2^(i+1) % 2^k) + digit n i := by
  rw [Nat.pow_succ', Nat.mod_mul, Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_comm]
  rfl

theorem sliceBound (small : n < modulus) (i k : Nat) :
    n / 2^i % 2^k < modulus :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)) small

theorem combine (small : n < modulus)
    (bits : ∀ j, i ≤ j → j < i+k → v j = digit n j) :
    join v i k = n / 2^i % 2^k := by
  induction k generalizing i with
  | zero => simp [join,Nat.mod_one]
  | succ k ih =>
    rw [join,ih (i := i+1) (fun j a b => bits j (by omega) (by omega)),
      bits i (by omega) (by omega),← expand,Nat.mod_eq_of_lt (sliceBound small i (k+1))]

theorem joinEnabled (ok : Represents v n) (count : k ≤ 31) :
    join v 0 k = n % 2^k := by
  have eq := combine (v := v) (i := 0) (k := k) (exactReconstruction ok).2
    (fun j _ hi => by rw [exactWire ok (by omega),shiftMask])
  simpa using eq

theorem fullRoundTrip (ok : Represents v n) : join v 0 31 = n := by
  have small : n < 2^31 := Nat.lt_trans (exactReconstruction ok).2 (by decide)
  rw [joinEnabled ok (Nat.le_refl _),Nat.mod_eq_of_lt small]

theorem atMost (ok : Represents v n) (count : k ≤ 31) : join v 0 k ≤ n := by
  rw [joinEnabled ok count]
  exact Nat.mod_le _ _

theorem smallRoundTrip (ok : Represents v n) (count : k ≤ 31) :
    join v 0 k = n ↔ n < 2^k := by
  rw [joinEnabled ok count]
  exact ⟨fun e => e ▸ Nat.mod_lt n (Nat.two_pow_pos _),Nat.mod_eq_of_lt⟩

theorem joinReceived {p wires : Row} (active : live p k) (ok : Represents v n)
    (wiring : ∀ i < k, output p v i = some ⟨p (1+i),base (wires i)⟩) :
    join wires 0 k = partialValue v k := by
  have eq := combine (v := wires) (i := 0) (k := k) (exactReconstruction ok).2
  rw [exactLow ok active.2.1]
  suffices h : ∀ j, 0 ≤ j → j < 0+k → wires j = digit n j by simpa using eq h
  intro i _ pos
  have lt : i < k := by omega
  have routed := (wiring i lt).symm.trans (enabled active ok lt)
  simp only [Option.some.injEq,Link.mk.injEq,true_and] at routed
  rw [shiftMask] at routed
  simpa [base] using congrFun routed 0

end Ghost.Bits

#print axioms Ghost.Bits.expand
#print axioms Ghost.Bits.sliceBound
#print axioms Ghost.Bits.combine
#print axioms Ghost.Bits.joinEnabled
#print axioms Ghost.Bits.fullRoundTrip
#print axioms Ghost.Bits.atMost
#print axioms Ghost.Bits.smallRoundTrip
#print axioms Ghost.Bits.joinReceived
