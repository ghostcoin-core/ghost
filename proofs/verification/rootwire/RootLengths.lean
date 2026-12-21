import RootLayout
import FrameReader

namespace Ghost.RootWire
open Frame

inductive Path where
  | bundle | payment
deriving DecidableEq

def width : Path → Nat
  | .bundle => revealWidth
  | .payment => publicWidth

def code : Path → Nat
  | .bundle => bundleCode
  | .payment => publicCode

theorem widths : width .bundle = 655 ∧ width .payment = 84 ∧
    bindingBytes = 11 ∧ keyBytes = 124 ∧ bundleCode = 1 ∧ publicCode = 2 := by decide

theorem positive (p : Path) : 0 < width p := by cases p <;> decide

def byteCount (p : Path) (n : Nat) := bindingBytes + n * width p
def entries (p : Path) (n : Nat) := (n-bindingBytes) / width p

def fits (p : Path) (n : Nat) :=
  decide (bindingBytes ≤ n ∧ 0 < n-bindingBytes ∧
    (n-bindingBytes) % width p = 0 ∧ entries p n < 2^32)

theorem countEq (p : Path) (n : Nat) : entries p (byteCount p n) = n := by
  rw [entries,byteCount,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (positive p)]

theorem exactSize {p : Path} {n : Nat} (h : fits p n = true) :
    byteCount p (entries p n) = n ∧ 0 < entries p n ∧ entries p n < 2^32 := by
  rw [fits,decide_eq_true_eq] at h
  obtain ⟨above,someBytes,noRemainder,small⟩ := h
  have eq : entries p n * width p = n-bindingBytes := by
    have := Nat.mod_add_div (n-bindingBytes) (width p)
    rw [noRemainder,Nat.zero_add,Nat.mul_comm] at this
    exact this
  refine ⟨by rw [byteCount,eq];omega,?_,small⟩
  by_cases zero : entries p n = 0
  · rw [zero,Nat.zero_mul] at eq
    omega
  omega

theorem accepts (p : Path) {n : Nat} :
    fits p (byteCount p n) = true ↔ 0 < n ∧ n < 2^32 := by
  rw [fits,decide_eq_true_eq,countEq,byteCount,Nat.add_sub_cancel_left,Nat.mul_mod_left]
  have pos := positive p
  simp [Nat.mul_pos_iff_of_pos_right pos]

theorem lengthUnique {p : Path} {n m : Nat} (eq : byteCount p n = byteCount p m) : n = m := by
  simpa only [countEq] using congrArg (entries p) eq

theorem onBoundary {p : Path} {n k : Nat} (small : k < width p) :
    fits p (byteCount p n + k) = true ↔ k = 0 ∧ 0 < n ∧ n < 2^32 := by
  have rem : (byteCount p n + k - bindingBytes) % width p = k := by
    rw [byteCount,Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_mod,Nat.mul_mod_left,
      Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt small]
  constructor
  · intro ok
    have eq := (of_decide_eq_true (show decide _ = true from ok)).2.2.1
    rw [rem] at eq
    subst k
    exact ⟨rfl,(accepts p).mp ok⟩
  · rintro ⟨rfl,h⟩
    exact (accepts p).mpr h

end Ghost.RootWire

#print axioms Ghost.RootWire.widths
#print axioms Ghost.RootWire.positive
#print axioms Ghost.RootWire.countEq
#print axioms Ghost.RootWire.exactSize
#print axioms Ghost.RootWire.accepts
#print axioms Ghost.RootWire.lengthUnique
#print axioms Ghost.RootWire.onBoundary
