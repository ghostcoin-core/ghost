import History

namespace Ghost.Escrow

-- Bounds for the four accounting words and the four opaque metadata words.
def Words.inRange (w : Words) :=
  w.w0 < 2^256 ∧ w.w1 < 2^256 ∧ w.w2 < 2^256 ∧ w.w3 < 2^256 ∧
  w.w4 < 2^256 ∧ w.w5 < 2^256 ∧ w.w6 < 2^256 ∧ w.w7 < 2^256

def Words.present (w : Words) :=
  w.w0 ≠ 0 ∨ w.w1 ≠ 0 ∨ w.w2 ≠ 0 ∨ w.w3 ≠ 0

variable {s u : Slot}

set_option maxHeartbeats 1600000 in
theorem withinWords (v : Valid s) : (encode s).inRange := by
  obtain ⟨policy,height,time,params,tag,salt,instruction⟩ := v.widths
  simp only [Words.inRange,encode]
  split <;> omega

theorem neverAbsent (v : Valid s) : (encode s).present := by
  have locked := v.amount
  unfold amountBound at locked
  refine Or.inr (Or.inl ?_)
  simp only [encode]
  omega

set_option maxHeartbeats 3500000 in
theorem readBack (v : Valid s) : decode (encode s) = s := by
  obtain ⟨p,h,t,_⟩ := v.widths
  have amount := v.amount
  have n := v.nonce
  obtain ⟨r,paid,recommitted,debit,loss⟩ := individualBounds v
  unfold amountBound at amount r paid recommitted debit loss
  unfold nonceBound at n
  cases s with
  | mk policy active nonce remaining locked height time paidOut returned charges forfeited params tag salt instruction =>
    cases active <;>
      simp only [encode,decode,Slot.mk.injEq,ite_true,Bool.false_eq_true,ite_false,
        decide_eq_true_eq,decide_eq_false_iff_not,and_true] at * <;> omega

theorem injective (v : Valid s) (w : Valid u) (same : encode s = encode u) : s = u :=
  (readBack v).symm.trans ((congrArg decode same).trans (readBack w))

theorem closedDurable (v : Valid s) (off : s.active = false) :
    (encode s).present ∧ (decode (encode s)).active = false ∧
    (encode s).w4 = 0 ∧ (encode s).w5 = 0 ∧ (encode s).w6 = 0 ∧ (encode s).w7 = 0 :=
  ⟨neverAbsent v,by rw [readBack v,off],v.closed off⟩

-- The occupied-word rule is independent of the active flag. Even a
-- closed slot has a positive original amount and refuses a second opening.
def emptyForOpening (w : Words) := ¬w.present

theorem cannotReopen {rs} (v : Valid s) (h : Trace s rs u) :
    ¬emptyForOpening (encode u) :=
  fun absent => absent (neverAbsent (survives v h))

theorem resumed {rs} (v : Valid s) (h : Trace s rs u) (r : Request) :
    enabled (decode (encode u)) r ↔ enabled u r := by
  rw [readBack (survives v h)]

theorem replayRefused {rs n} (v : Valid s) (h : Trace s rs u) (used : n ∈ sequence rs)
    (expected debit : Nat) : ¬ enabled (decode (encode u)) (.debit n expected debit) := by
  rw [resumed v h]
  exact alreadyCharged h used expected debit

end Ghost.Escrow

#print axioms Ghost.Escrow.withinWords
#print axioms Ghost.Escrow.neverAbsent
#print axioms Ghost.Escrow.readBack
#print axioms Ghost.Escrow.injective
#print axioms Ghost.Escrow.closedDurable
#print axioms Ghost.Escrow.cannotReopen
#print axioms Ghost.Escrow.resumed
#print axioms Ghost.Escrow.replayRefused
