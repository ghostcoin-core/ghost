import BodyCodec

namespace Ghost.CommitBody
open Opening

def Allowed (k : Kind) (v : Nat) : Prop :=
  match k with
  | .coinV2 => 0 < v ∧ v < 2^96
  | .dataV2 => v = nodeReserve

theorem bounds :
    goMax = rustMax ∧ goMax + 1 = 2^96 ∧ goReserve = nodeReserve ∧
    rustReserve = nodeReserve ∧ nodeReserve < 2^96 ∧ nodeReserve > 0 := by decide +kernel

theorem amountBound {k v} (h : Allowed k v) : 0 < v ∧ v < 2^96 := by
  cases k with
  | coinV2 => exact h
  | dataV2 =>
    change v = nodeReserve at h
    rw [h]
    decide +kernel

theorem rustConstructor (v : Nat) : rustAmount v = true ↔ v < 2^96 := by
  simp [rustAmount, rustMax]
  omega

theorem rustDataValue (v : Nat) : rustData v = true ↔ Allowed .dataV2 v := by
  simp [rustData, Allowed, nodeReserve, rustReserve]

-- For strictly positive big.Int the uint256 conversion overflows from
-- 2^256 onward. Negative and nil values fail before this conversion.
theorem coinRule (v : Int) :
    goAmount .coinV2 (some v) = .ok ↔ 0 < v ∧ v < (2:Int)^96 := by
  simp [goAmount, goMax]
  split <;> simp_all <;> omega

theorem reserveRule (v : Int) :
    goAmount .dataV2 (some v) = .ok ↔ v = (nodeReserve : Int) := by
  simp [goAmount, goReserve, nodeReserve]

theorem amountIff (k : Kind) (a : Option Int) :
    goAmount k a = .ok ↔ ∃ v : Nat, a = some (v : Int) ∧ Allowed k v := by
  cases a with
  | none => cases k <;> simp [goAmount]
  | some x =>
    cases k with
    | coinV2 =>
      rw [coinRule]
      constructor
      · intro h
        exact ⟨x.toNat, by congr 1; omega, by unfold Allowed; omega⟩
      · rintro ⟨v,h,hv⟩
        have := amountBound hv
        injection h
        omega
    | dataV2 =>
      rw [reserveRule]
      constructor
      · intro h
        exact ⟨nodeReserve, congrArg some h, rfl⟩
      · rintro ⟨v,h,hv⟩
        change v = nodeReserve at hv
        exact (Option.some.inj h).trans (congrArg Int.ofNat hv)

theorem rejectFrame {k w a} (h : goFrame w = false) :
    goParse k w a = .frame := by simp [goParse,h]

theorem rejectFingerprint {k w a} (h : goFrame w = true)
    (f : nonzero (goFields w).fp = false) : goParse k w a = .zeroF := by
  simp [goParse,h,f]

theorem rejectTag {k w a} (h : goFrame w = true)
    (f : nonzero (goFields w).fp = true) (t : nonzero (goFields w).tag = false) :
    goParse k w a = .zeroTag := by simp [goParse,h,f,t]

theorem afterFields {k w a} (h : goFrame w = true)
    (f : nonzero (goFields w).fp = true) (t : nonzero (goFields w).tag = true) :
    goParse k w a = goAmount k a := by simp [goParse,h,f,t]

theorem amountRefusal {k a} (h : ¬∃ v : Nat, a = some (v : Int) ∧ Allowed k v) :
    goAmount k a = match k with | .coinV2 => .amount | .dataV2 => .reserve := by
  rw [← amountIff] at h
  cases k <;> cases a <;> simp [goAmount] at h ⊢
  · intro pos small
    rw [if_neg (Int.not_le.mpr pos)] at h
    simp [Int.not_le.mpr small] at h
    exact h
  · exact h

theorem parseIff (k : Kind) (w : Wire) (a : Option Int) :
    goParse k w a = .ok ↔ goFrame w = true ∧ nonzero (goFields w).fp = true ∧
      nonzero (goFields w).tag = true ∧ ∃ v : Nat, a = some (v : Int) ∧ Allowed k v := by
  rw [← amountIff]
  cases h : goFrame w <;> cases f : nonzero (goFields w).fp <;>
    cases t : nonzero (goFields w).tag <;> simp [goParse,h,f,t]

theorem preparedParse {p : Parts} (h : Sized p) (k : Kind) (a : Option Int) :
    goParse k (rustPayload p) a = .ok ↔ nonzero p.fp = true ∧ nonzero p.tag = true ∧
      ∃ v : Nat, a = some (v : Int) ∧ Allowed k v := by
  rw [parseIff, frameBuilt h, roundTrip h]
  simp

-- A non-commit call is outside these two gates. An intrinsic gas error
-- or an insufficient limit wins over every parser result in checkCommit.
theorem notRouted {to w a g limit} (h : to ≠ some commitEntry) (j : to ≠ some dataEntry) :
    goPool to w a = .skip ∧ goState to w a g limit = .skip := by
  change to ≠ some goCoinEntry at h
  change to ≠ some goDataEntry at j
  simp [goPool, goState, goRoute, h, j]

def destination : Kind → Nat
  | .coinV2 => commitEntry
  | .dataV2 => dataEntry

theorem poolRoute (k : Kind) (w : Wire) (a : Option Int) :
    goPool (some (destination k)) w a = goParse k w a := by cases k <;> rfl

theorem stateRoute (k : Kind) (w : Wire) (a : Option Int) (g : Option Nat) (limit : Nat) :
    goState (some (destination k)) w a g limit =
      match g with
      | none => .intrinsic
      | some cost => if limit < cost then .gas else goParse k w a := by
  cases k <;> cases g <;> rfl

theorem gatesAgree (to : Option Nat) (w : Wire) (a : Option Int) {cost limit : Nat}
    (h : cost ≤ limit) : goState to w a (some cost) limit = goPool to w a := by
  simp [goState, goPool, Nat.not_lt.mpr h]

#print axioms bounds
#print axioms amountBound
#print axioms rustConstructor
#print axioms rustDataValue
#print axioms coinRule
#print axioms reserveRule
#print axioms amountIff
#print axioms rejectFrame
#print axioms rejectFingerprint
#print axioms rejectTag
#print axioms afterFields
#print axioms amountRefusal
#print axioms parseIff
#print axioms preparedParse
#print axioms notRouted
#print axioms poolRoute
#print axioms stateRoute
#print axioms gatesAgree

end Ghost.CommitBody
