import HeaderWork

namespace Ghost.Clock

structure Case where
  profile : Profile
  g : Nat
  h : Nat
  t : Nat
  e : Int
  shift : Int
  f : Nat
  multiplier : Nat
  d : Nat

def Case.passes (x : Case) : Bool :=
  let e := exponent (lag x.profile x.g x.h x.t)
  x.e == e && x.shift == shifts e && x.f == fraction e &&
    x.multiplier == adjustment (fraction e) &&
    x.d == nodeExpected x.profile x.g x.h x.t &&
    x.d == clientExpected x.profile x.g x.h x.t

structure TimeCase where
  parent : Nat
  t : Nat
  now : Nat
  observed : Check

def TimeCase.passes (x : TimeCase) : Bool :=
  decide (nodeTime x.parent x.t x.now = x.observed)

theorem passedValue {x : Case} (h : x.passes = true) :
    x.d = required x.profile x.g x.h x.t := by
  simp only [Case.passes,Bool.and_eq_true,beq_iff_eq] at h
  exact h.2.trans (requiredClient _ _ _ _)

end Ghost.Clock

#print axioms Ghost.Clock.passedValue
