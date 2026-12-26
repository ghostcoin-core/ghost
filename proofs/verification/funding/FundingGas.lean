import ExtractedFunding

namespace Ghost.Funding

theorem widths : payloadWidth = 446 ∧ maxAmount = 2^96 - 1 ∧
    reserve = 250000000000000000 ∧ execution = 200000 ∧ maxEnvelope = 9902 := by decide

theorem amounts (n v : Nat) : amountOf n = some v ↔ n < 2^96 ∧ n = v := by
  unfold amountOf maxAmount
  split <;> simp <;> omega

theorem reserveFits : amountOf reserve = some reserve ∧ 0 < reserve := by decide

theorem addresses : coinEntry.length = 20 ∧ dataEntry.length = 20 ∧ coinEntry ≠ dataEntry ∧
    coinEntry = [103, 104, 111, 115, 116, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] ∧
    dataEntry = [103, 104, 111, 115, 116, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7] := by decide

theorem schemes (s e : Nat) : surcharge s = some e ↔
    s = 1 ∧ e = 62744 ∨ s = 3 ∧ e = 63256 ∨ s = 4 ∧ e = 159232 := by
  unfold surcharge
  split <;> simp_all <;> omega

theorem supported (s : Nat) : surcharge s = none ↔ s ≠ 1 ∧ s ≠ 3 ∧ s ≠ 4 := by
  unfold surcharge
  split <;> simp_all <;> omega

theorem pricing (s e : Nat) (h : surcharge s = some e) :
    ∃ k sig, wireWidths s = some (k,sig) ∧
      e = 16 * (2 + k + sig) + (if s = 4 then 12000 else 3000) := by
  rcases (schemes s e).mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨1312,2420,by decide⟩
  · exact ⟨1344,2420,by decide⟩
  · exact ⟨1344,7856,by decide⟩

theorem wireSupported (s k sig : Nat) (h : wireWidths s = some (k,sig)) :
    (s = 1 ∨ s = 3 ∨ s = 4) ∧ k ≤ 1344 ∧ sig ≤ 7856 := by
  unfold wireWidths at h
  split at h <;> simp_all <;> omega

def nonzero (p : Bytes) := (p.filter (· != 0)).length

theorem countBound (p : Bytes) : nonzero p ≤ p.length := by
  exact List.length_filter_le _ _

theorem charge (p : Bytes) : payloadGas p = 4 * p.length + 12 * nonzero p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    unfold payloadGas nonzero at *
    by_cases hb : b = 0
    · subst b
      simp [price] at *
      omega
    · simp [price, hb] at *
      omega

theorem chargeBounds (p : Bytes) : 4 * p.length ≤ payloadGas p ∧ payloadGas p ≤ 16 * p.length := by
  rw [charge]
  have := countBound p
  omega

theorem partialSum (p q : Bytes) (width : (p ++ q).length = payloadWidth) :
    payloadGas p ≤ 7136 ∧ payloadGas q ≤ 7136 ∧ payloadGas p + payloadGas q ≤ 7136 := by
  have := (chargeBounds p).2
  have := (chargeBounds q).2
  simp only [List.length_append, payloadWidth] at width
  omega

theorem exactGas (p : Bytes) (e : Nat) (width : p.length = payloadWidth) :
    gasLimit (payloadGas p) e = 222784 + 12 * nonzero p + e := by
  rw [charge, width]
  unfold gasLimit execution payloadWidth
  omega

theorem gasRange {p : Bytes} {e s : Nat} (width : p.length = payloadWidth)
    (ok : surcharge s = some e) :
    285528 ≤ gasLimit (payloadGas p) e ∧ gasLimit (payloadGas p) e ≤ 387368 := by
  rw [exactGas p e width]
  have := countBound p
  unfold payloadWidth at width
  rcases (schemes _ _).mp ok with h|h|h <;> omega

theorem gasFits {p : Bytes} {e s : Nat} (width : p.length = payloadWidth)
    (ok : surcharge s = some e) :
    21000 + payloadGas p ≤ max64 ∧ 21000 + payloadGas p + e ≤ max64 ∧
    gasLimit (payloadGas p) e ≤ max64 := by
  have h := (gasRange width ok).2
  unfold gasLimit execution at h
  unfold gasLimit max64 execution
  omega

theorem checkedDebit (t : Terms) (value gas : Nat) (fits : t.limit ≤ max128) :
    debitCheck t value gas =
      if value + t.fee * gas ≤ t.limit then some (value + t.fee * gas) else none := by
  unfold debitCheck checked
  by_cases prod : t.fee * gas ≤ max128
  · by_cases total : value + t.fee * gas ≤ max128
    · simp [prod, total, Option.filter]
    · have high : ¬value + t.fee * gas ≤ t.limit := by omega
      simp [prod, total, high]
  · have high : ¬value + t.fee * gas ≤ t.limit := by omega
    simp [prod, high]

theorem multiplicationOverflow (t : Terms) (value gas : Nat) (h : max128 < t.fee * gas) :
    debitCheck t value gas = none := by
  simp [debitCheck, checked, Nat.not_le.mpr h]

theorem additionOverflow (t : Terms) (value gas : Nat) (h : t.fee * gas ≤ max128)
    (over : max128 < value + t.fee * gas) : debitCheck t value gas = none := by
  simp [debitCheck, checked, h, Nat.not_le.mpr over]

theorem debitExact (t : Terms) (value gas debit : Nat) (fits : t.limit ≤ max128) :
    debitCheck t value gas = some debit ↔ value + t.fee * gas = debit ∧ debit ≤ t.limit := by
  rw [checkedDebit t value gas fits]
  split <;> simp <;> omega

theorem boundedCharge {t : Terms} {value gas debit actualPrice used : Nat}
    (fits : t.limit ≤ max128) (ok : debitCheck t value gas = some debit)
    (priceCap : actualPrice ≤ t.fee) (gasCap : used ≤ gas) :
    value + actualPrice * used ≤ debit ∧ debit ≤ t.limit ∧
    t.fee * gas ≤ max128 ∧ debit ≤ max128 := by
  have := (debitExact _ _ _ _ fits).mp ok
  have := Nat.mul_le_mul priceCap gasCap
  omega

#print axioms widths
#print axioms amounts
#print axioms reserveFits
#print axioms addresses
#print axioms schemes
#print axioms supported
#print axioms pricing
#print axioms wireSupported
#print axioms countBound
#print axioms charge
#print axioms chargeBounds
#print axioms partialSum
#print axioms exactGas
#print axioms gasRange
#print axioms gasFits
#print axioms checkedDebit
#print axioms multiplicationOverflow
#print axioms additionOverflow
#print axioms debitExact
#print axioms boundedCharge

end Ghost.Funding
