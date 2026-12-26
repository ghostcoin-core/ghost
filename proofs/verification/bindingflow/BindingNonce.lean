import BindingOrder

namespace Ghost.BindingFlow

open Ghost.Opening (Holder)

abbrev Nonces := Holder → Nat

def advance (n : Nonces) (r : Row) : Nonces := fun q =>
  if q = r.order.payer then r.order.nonce + 1 else n q

def finalNonces (n : Nonces) (rows : List Row) := rows.foldl advance n

def sent (q : Holder) (rows : List Row) :=
  (rows.filter fun r => r.order.payer == q).length

-- The nonce belongs to the payer. A second payment by the same account
-- must see the increment even if another payer intervened.
def valid (network : Nat) : Nonces → List Row → Prop
  | _, [] => True
  | n, r :: rs => r.order.network = network ∧ r.order.nonce = n r.order.payer ∧
    r.order.nonce + 1 < 2^64 ∧ charge r ≤ r.order.limit ∧ valid network (advance n r) rs

def check (network : Nat) : Nonces → List Row → Bool
  | _, [] => true
  | n, r :: rs => r.order.network == network && r.order.nonce == n r.order.payer &&
    decide (r.order.nonce + 1 < 2^64) && decide (charge r ≤ r.order.limit) &&
    check network (advance n r) rs

variable {network : Nat} {n : Nonces} {r : Row} {rs : List Row}

theorem checkIff : check network n rs = true ↔ valid network n rs := by
  induction rs generalizing n with
  | nil => simp [check,valid]
  | cons _ _ ih => simp [check,valid,ih,and_assoc]

theorem scanAppend (n : Nonces) (a b : List Row) :
    finalNonces n (a ++ b) = finalNonces (finalNonces n a) b := by
  simp [finalNonces]

theorem validAppend (a b : List Row) :
    valid network n (a ++ b) ↔ valid network n a ∧ valid network (finalNonces n a) b := by
  induction a generalizing n with
  | nil => simp [valid,finalNonces]
  | cons r a ih => simp [valid,ih,finalNonces,and_assoc]

theorem finalCount (ok : valid network n rs) (q : Holder) :
    finalNonces n rs q = n q + sent q rs := by
  induction rs generalizing n with
  | nil => simp [finalNonces,sent]
  | cons r rs ih =>
    obtain ⟨_,nonce,_,_,rest⟩ := ok
    change finalNonces (advance n r) rs q = _
    rw [ih rest]
    by_cases h : r.order.payer = q
    · subst q
      simp [sent,advance,nonce,Nat.add_assoc,Nat.add_comm]
    · simp [sent,advance,h,Ne.symm h]

theorem inRange (ok : valid network n rs) (width : ∀ q, n q < 2^64) :
    ∀ q, finalNonces n rs q < 2^64 := by
  induction rs generalizing n with
  | nil => exact width
  | cons r rs ih =>
    obtain ⟨_,_,below,_,rest⟩ := ok
    apply ih rest
    intro q
    unfold advance
    split
    · exact below
    · exact width _

theorem atPosition {a b : List Row} (ok : valid network n (a ++ r :: b)) :
    r.order.network = network ∧ r.order.nonce = n r.order.payer + sent r.order.payer a ∧
    r.order.nonce + 1 < 2^64 ∧ charge r ≤ r.order.limit := by
  obtain ⟨left,net,nonce,width,room,_⟩ := (validAppend _ _).mp ok
  exact ⟨net,nonce.trans (finalCount left _),width,room⟩

theorem strictOrder {a b c : List Row} {t : Row}
    (ok : valid network n (a ++ r :: b ++ t :: c)) (same : r.order.payer = t.order.payer) :
    r.order.nonce < t.order.nonce := by
  have two := (atPosition (a := a ++ r :: b) ok).2.1
  rw [List.append_assoc] at ok
  have one := (atPosition (a := a) ok).2.1
  rw [one,two,same]
  simp [sent,List.filter_append,same]

theorem noRepeat {a b c : List Row} :
    check network n (a ++ r :: b ++ r :: c) = false := by
  cases p : check network n (a ++ r :: b ++ r :: c) with
  | false => rfl
  | true => exact False.elim (Nat.lt_irrefl _ (strictOrder (checkIff.mp p) rfl))

#print axioms checkIff
#print axioms scanAppend
#print axioms validAppend
#print axioms finalCount
#print axioms inRange
#print axioms atPosition
#print axioms strictOrder
#print axioms noRepeat

end Ghost.BindingFlow
