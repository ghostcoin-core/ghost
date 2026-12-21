import Trim
import UnitsConfig

namespace Ghost.Units

structure Parts where
  whole : List Nat
  frac : List Nat
  deriving DecidableEq

-- The two digit lists after trimming and matching the page's syntax.
-- An empty fractional part means there is no decimal point.
def WellFormed (p : Parts) :=
  p.whole ≠ [] ∧ Valid 10 p.whole ∧ Valid 10 p.frac ∧ p.frac.length ≤ decimals

instance (p : Parts) : Decidable (WellFormed p) := by unfold WellFormed; infer_instance

def units (p : Parts) := value 10 p.whole * scale + value 10 (padded decimals p.frac)
def parse (p : Parts) := if WellFormed p ∧ units p ≤ maximum then some (units p) else none
def pay (p : Parts) := if parse p = some 0 then none else parse p

def formatUnits (v : Nat) : Parts :=
  ⟨minimal (encode 10 11 (v / scale)),trailing (encode 10 decimals (v % scale))⟩

variable {p : Parts} {v : Nat}

theorem profile : scale = 10^decimals ∧ decimals = 18 ∧ maximum+1 = 2^96 ∧
    maximum/scale < 10^11 := by decide

theorem exactDecimal (p : Parts) :
    units p = value 10 p.whole * 10^decimals +
      value 10 p.frac * 10^(decimals-p.frac.length) := by
  rw [units,paddedValue,profile.1]

theorem parseIff (p : Parts) (v : Nat) :
    parse p = some v ↔ WellFormed p ∧ units p ≤ maximum ∧ units p = v := by
  unfold parse
  split
  · rename_i accepted
    simp [accepted.1,accepted.2]
  · rename_i refused
    exact ⟨fun h => by contradiction, fun h => False.elim (refused ⟨h.1,h.2.1⟩)⟩

theorem positiveOnly (p : Parts) (v : Nat) :
    pay p = some v ↔ WellFormed p ∧ 0 < v ∧ v ≤ maximum ∧ units p = v := by
  unfold pay
  by_cases z : parse p = some 0
  · rw [if_pos z]
    have := (parseIff p 0).mp z
    simp [this.2.2]
    omega
  · rw [if_neg z,parseIff]
    rw [parseIff] at z
    constructor
    · rintro ⟨a,b,c⟩
      refine ⟨a,?_,by omega,c⟩
      have ne : units p ≠ 0 := fun h => z ⟨a,b,h⟩
      omega
    · rintro ⟨a,_,b,c⟩
      exact ⟨a,by omega,c⟩

theorem aboveRange (over : maximum < units p) : parse p = none := by
  simp [parse,Nat.not_le.mpr over]

theorem tooManyPlaces (long : decimals < p.frac.length) : parse p = none := by
  simp [parse,WellFormed,Nat.not_le.mpr long]

theorem formattedValid (v : Nat) : WellFormed (formatUnits v) := by
  simp only [WellFormed,formatUnits]
  have w := encodedDigits (by decide : 0 < 10) 11 (v / scale)
  have f := encodedDigits (by decide : 0 < 10) decimals (v % scale)
  have short := trailingBound (encode 10 decimals (v % scale))
  rw [encodedLength] at short
  exact ⟨nonempty (encode 10 11 (v / scale)),minimalValid (by decide) w,trailingValid f,short⟩

theorem canonical (v : Nat) :
    ((formatUnits v).whole = [0] ∨ (formatUnits v).whole.head? ≠ some 0) ∧
    (formatUnits v).frac.getLast? ≠ some 0 := by
  simp only [formatUnits]
  exact ⟨canonicalWhole (encode 10 11 (v / scale)), noTrailing (encode 10 decimals (v % scale))⟩

theorem formattedValue (ok : v ≤ maximum) : units (formatUnits v) = v := by
  have fits : v / scale < 10^11 := Nat.lt_of_le_of_lt (Nat.div_le_div_right ok) profile.2.2.2
  have part : v % scale < 10^decimals := by
    rw [←profile.1]
    exact Nat.mod_lt _ (by decide)
  have h := recoverFraction (encode 10 decimals (v % scale))
  rw [encodedLength] at h
  simp only [units,formatUnits,minimalValue,h,exactWidth (by decide : 0 < 10) fits,
    exactWidth (by decide : 0 < 10) part]
  exact Nat.div_add_mod' _ _

theorem roundTrip (ok : v ≤ maximum) : parse (formatUnits v) = some v := by
  have h := formattedValue ok
  exact (parseIff _ _).mpr ⟨formattedValid _,by rw [h]; exact ok,h⟩

theorem displayFaithful {a b : Nat} (small : a ≤ maximum) (small' : b ≤ maximum)
    (eq : formatUnits a = formatUnits b) : a = b := by
  have h := congrArg parse eq
  rw [roundTrip small,roundTrip small'] at h
  exact Option.some.inj h

theorem typedAmount (accepted : pay p = some v) :
    pay (formatUnits v) = some v ∧ units (formatUnits v) = units p := by
  obtain ⟨_,pos,fit,same⟩ := (positiveOnly _ _).mp accepted
  exact ⟨(positiveOnly _ _).mpr ⟨formattedValid _,pos,fit,formattedValue fit⟩,
    (formattedValue fit).trans same.symm⟩

end Ghost.Units

#print axioms Ghost.Units.profile
#print axioms Ghost.Units.exactDecimal
#print axioms Ghost.Units.parseIff
#print axioms Ghost.Units.positiveOnly
#print axioms Ghost.Units.aboveRange
#print axioms Ghost.Units.tooManyPlaces
#print axioms Ghost.Units.formattedValid
#print axioms Ghost.Units.canonical
#print axioms Ghost.Units.formattedValue
#print axioms Ghost.Units.roundTrip
#print axioms Ghost.Units.displayFaithful
#print axioms Ghost.Units.typedAmount
