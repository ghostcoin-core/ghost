import FrontInvariant

namespace Ghost.Opening
namespace Frontier

-- The specification computes every node from its two children. It
-- does not consult any stored frontier slot or completed root.
def levels (K : Hash) (tag : List Nat) (l : Nat) (a : Layer) : Nat → Layer
  | 0 => a
  | h+1 => pairs K tag (l+h) (levels K tag l a h)

theorem compress (K tag l a h) :
    levels K tag l a (h+1) = levels K tag (l+1) (pairs K tag l a) h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [levels,ih,show l+(h+1) = l+1+h by omega]
    conv => rhs; rw [levels]

def Padded (K : Hash) (tag : List Nat) (l n : Nat) (a : Layer) :=
  ∀ i ≥ n, a i = zero K tag l

variable {K : Hash} {tag : List Nat} {h l n : Nat} {a : Layer} {f : Front}

theorem complete (full : Represents K tag f h l (2^h) a) :
    f.finalRoot = levels K tag l a h 0 := by
  induction h generalizing l a with
  | zero => exact full rfl
  | succ h ih =>
    rw [Represents, Nat.pow_succ] at full
    have half := full.2
    rw [Nat.mul_div_cancel _ (by decide : 0 < 2)] at half
    rw [compress]
    exact ih half

theorem padding (p : Padded K tag l n a) (v : Digest) :
    Padded K tag l (n+1) (patch a n v) := by
  intro i hi
  rw [patch,if_neg (show i ≠ n by omega),p i (by omega)]

theorem partialRoot (ok : Represents K tag f h l n a) (room : n < 2^h)
    (later : Padded K tag l (n+1) a) :
    climb K tag f h l n (a n) = levels K tag l a h 0 := by
  induction h generalizing l n a with
  | zero =>
    have eq : n = 0 := by omega
    rw [eq,climb,levels]
  | succ h ih =>
    rw [Represents] at ok
    rw [Nat.pow_succ] at room
    have empty : Padded K tag (l+1) (n/2+1) (pairs K tag l a) := by
      intro i hi
      rw [pairs,later (2*i) (by omega),later (2*i+1) (by omega),zero]
    rw [climb,compress,← ih ok.2 (by omega) empty]
    by_cases bit : n % 2 = 1
    · rw [if_pos bit,ok.1 bit,pairs,show 2*(n/2)+1 = n by omega,show 2*(n/2) = n-1 by omega]
    · rw [if_neg bit,pairs,show 2*(n/2) = n by omega,later (n+1) (by omega)]

structure Correct (K : Hash) (tag : List Nat) (h n : Nat) (f : Front) (a : Layer) : Prop where
  fits : n ≤ 2^h
  model : Represents K tag f h 0 n a
  padded : Padded K tag 0 n a

theorem readRoot (s : Correct K tag h n f a) :
    root K tag f h n = levels K tag 0 a h 0 := by
  rw [root]
  split
  next full =>
    subst n
    exact complete s.model
  next more =>
    have room := Nat.lt_of_le_of_ne s.fits more
    have right := partialRoot s.model room (fun i hi => s.padded i (by omega))
    rw [s.padded n (by omega)] at right
    exact right

theorem extended (s : Correct K tag h n f a) (room : n < 2^h) (v : Digest) :
    Correct K tag h (n+1) (append K tag f h 0 n v) (patch a n v) :=
  ⟨room,modelStep s.model room v,padding s.padded v⟩

end Frontier

end Ghost.Opening
#print axioms Ghost.Opening.Frontier.compress
#print axioms Ghost.Opening.Frontier.complete
#print axioms Ghost.Opening.Frontier.padding
#print axioms Ghost.Opening.Frontier.partialRoot
#print axioms Ghost.Opening.Frontier.readRoot
#print axioms Ghost.Opening.Frontier.extended
