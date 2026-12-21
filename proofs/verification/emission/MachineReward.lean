import Supply

namespace Ghost.Emission

def limit : Nat := 2^256
def rshift (v d : Nat) := if 256 ≤ d then 0 else v / 2^d

/-- A word machine with the Go update order. k counts down from 24.
The subtraction argument includes a full modulus for unsigned wrap. -/
def machineStep (x k value : Nat) :=
  let tmp := rshift ((x * value) % limit) 128 / k
  (one + limit - tmp) % limit

def machine (x : Nat) : Nat → Nat → Nat
  | 0, value => value
  | k+1, value => machine x k (machineStep x (k+1) value)

def implementation (p : Profile) (height : Nat) :=
  if height = 0 then 0
  else
    let e := height - 1
    let d := 128 + min (e / period p) shiftMax
    let u := ((e % period p) * factor % limit) / period p
    let s := machine u terms one
    max (rshift ((initial p * s) % limit) d) (floorReward p)

theorem shiftMatches {v : Nat} (fits : v < limit) (d : Nat) :
    rshift v d = v / 2^d := by
  unfold rshift
  split
  · exact (allShifts v d fits (by assumption)).symm
  · rfl

theorem stepMatches {x : Nat} (small : x < factor) (k n : Nat) :
    machineStep x k (horner x (k+1) n) = horner x k (n+1) := by
  obtain ⟨product, exactSum, _⟩ := safeRound small k n
  have top : one < limit := by decide
  have fit := Nat.lt_of_le_of_lt (bounded x k (n+1)) top
  unfold machineStep
  rw [Nat.mod_eq_of_lt (show _ < limit from product), shiftMatches product]
  change (one + limit - dropAt x k (horner x (k+1) n)) % limit = _
  rw [show one + limit - dropAt x k (horner x (k+1) n) =
    horner x k (n+1) + limit by omega, Nat.add_mod_right, Nat.mod_eq_of_lt fit]

theorem countDown {x : Nat} (small : x < factor) (k n : Nat) :
    machine x k (horner x (k+1) n) = horner x 1 (n+k) := by
  induction k generalizing n with
  | zero => simp [machine]
  | succ k ih =>
    rw [machine, stepMatches small, ih, Nat.add_right_comm n 1 k, Nat.add_assoc n k 1]

theorem machineMatches {x : Nat} (small : x < factor) :
    machine x terms one = horner x 1 terms := by
  simpa only [horner, Nat.zero_add] using countDown small terms 0

theorem wordAgreement (p : Profile) (h : Nat) : implementation p h = reward p h := by
  unfold implementation reward
  split
  · rfl
  · have r := Nat.mod_lt (h - 1) (profiles p).1
    have u := usable r
    have mul := fixedProduct r
    have out := resultProduct p ((h - 1) % period p)
    unfold frac at out
    unfold scaled at u out
    dsimp only
    rw [Nat.mod_eq_of_lt (show _ < limit from mul), machineMatches u,
        Nat.mod_eq_of_lt (show _ < limit from out), shiftMatches out]
    rfl

end Ghost.Emission

#print axioms Ghost.Emission.shiftMatches
#print axioms Ghost.Emission.stepMatches
#print axioms Ghost.Emission.countDown
#print axioms Ghost.Emission.machineMatches
#print axioms Ghost.Emission.wordAgreement
