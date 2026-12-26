import TotalCodec

namespace Ghost.TotalWords

theorem carryChain (x y : Counter) :
    value (addOverflow x y).1 + limit * (addOverflow x y).2.val =
      value x + value y := by
  let a := plus64 x.a y.a 0
  let b := plus64 x.b y.b a.2
  let c := plus64 x.c y.c b.2
  have h0 := addLimb x.a y.a 0
  have h1 := addLimb x.b y.b a.2
  have h2 := addLimb x.c y.c b.2
  have h3 := addLimb x.d y.d c.2
  simp only [a, b, c, value, addOverflow, radix, limit, Fin.val_zero] at *
  omega

theorem borrowChain (x y : Counter) :
    value (sub x y) + value y = value x + limit * (ltFlag x y).val := by
  let a := minus64 x.a y.a 0
  let b := minus64 x.b y.b a.2
  let c := minus64 x.c y.c b.2
  have h0 := subLimb x.a y.a 0
  have h1 := subLimb x.b y.b a.2
  have h2 := subLimb x.c y.c b.2
  have h3 := subLimb x.d y.d c.2
  simp only [a, b, c, value, sub, ltFlag, radix, limit, Fin.val_zero] at *
  omega

theorem carryOut (x y : Counter) :
    (addOverflow x y).2.val ≠ 0 ↔ limit ≤ value x + value y := by
  have := carryChain x y
  have bound := valueLt (addOverflow x y).1
  unfold limit at *
  omega

theorem compareLt (x y : Counter) : (ltFlag x y).val ≠ 0 ↔ value x < value y := by
  have := borrowChain x y
  have bound := valueLt (sub x y)
  unfold limit at *
  omega

theorem compareGt (x y : Counter) : (gtFlag x y).val ≠ 0 ↔ value y < value x :=
  compareLt y x

theorem sumFits (x y : Counter) (h : value x + value y < limit) :
    (addOverflow x y).2.val = 0 ∧
    value (addOverflow x y).1 = value x + value y := by
  have z : (addOverflow x y).2.val = 0 := by
    apply Classical.byContradiction
    intro carry
    exact (Nat.not_le.mpr h) ((carryOut x y).mp carry)
  exact ⟨z, by simpa only [z, Nat.mul_zero, Nat.add_zero] using carryChain x y⟩

theorem difference (x y : Counter) (h : value y ≤ value x) :
    value (sub x y) = value x - value y := by
  have z : (ltFlag x y).val = 0 := by
    apply Classical.byContradiction
    intro borrow
    exact (Nat.not_lt.mpr h) ((compareLt x y).mp borrow)
  have eq := borrowChain x y
  rw [z, Nat.mul_zero] at eq
  omega

#print axioms carryChain
#print axioms borrowChain
#print axioms carryOut
#print axioms compareLt
#print axioms compareGt
#print axioms sumFits
#print axioms difference

end Ghost.TotalWords
