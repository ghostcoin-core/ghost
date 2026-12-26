namespace Ghost.TotalWords

/-- Interface to the two machine word instructions used by the counter
    code. Each input flag has one bit. The low result always fits a limb. -/
abbrev radix : Nat := 18446744073709551616
abbrev limit : Nat := 2^256
abbrev Limb := Fin radix
abbrev Flag := Fin 2

def limb (n : Nat) : Limb := ⟨n % radix, Nat.mod_lt _ (by decide)⟩

def plus64 (x y : Limb) (cin : Flag) : Limb × Flag :=
  let sum := x.val + y.val + cin.val
  (limb sum, if sum < radix then 0 else 1)

def minus64 (x y : Limb) (bin : Flag) : Limb × Flag :=
  let sub := y.val + bin.val
  (limb (x.val + radix - sub), if x.val < sub then 1 else 0)

theorem power : radix ^ 4 = limit := by decide

theorem addLimb (x y : Limb) (c : Flag) :
    (plus64 x y c).1.val + radix * (plus64 x y c).2.val =
      x.val + y.val + c.val := by
  have r : radix = 18446744073709551616 := rfl
  simp only [plus64, limb]
  split <;> simp only [Fin.val_zero, Fin.val_one, radix] <;> omega

theorem subLimb (x y : Limb) (c : Flag) :
    (minus64 x y c).1.val + y.val + c.val =
      x.val + radix * (minus64 x y c).2.val := by
  have r : radix = 18446744073709551616 := rfl
  simp only [minus64, limb]
  split <;> simp only [Fin.val_zero, Fin.val_one, radix] <;> omega

theorem carry64 (x y : Limb) (c : Flag) :
    (plus64 x y c).2.val ≠ 0 ↔ radix ≤ x.val + y.val + c.val := by
  have := addLimb x y c
  simp only [radix] at *
  omega

theorem borrow64 (x y : Limb) (c : Flag) :
    (minus64 x y c).2.val ≠ 0 ↔ x.val < y.val + c.val := by
  have := subLimb x y c
  simp only [radix] at *
  omega

#print axioms power
#print axioms addLimb
#print axioms subLimb
#print axioms carry64
#print axioms borrow64

end Ghost.TotalWords
