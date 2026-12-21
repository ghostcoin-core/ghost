import OpenGap
import Holding
import Identity
import LinkInsert

namespace Ghost.Borrow
open Opening

def word (n : Nat) := digit n 32

theorem represent (n : Nat) : Bytes32 (word n) := fun _ _ => Nat.mod_lt _ (by decide)

theorem roundTrip {n} (small : n < 2^256) : amount (word n) = n :=
  wordRoundTrip _ 32 small

def permits (ix : Index) (m i : Nat) (w : Aux) :=
  ∃ c, ix i = some c ∧ Accept (word c.key) (word m) (word c.next) w

variable {a : Spend.Address} {s : Spend.Store} {ix : Index} {m i j : Nat}

theorem ownerIff (history : Indexed a s ix) (key : positive m) (i : Nat) :
    (∃ w, permits ix m i w) ↔ Owner ix m i := by
  have chain := Links.allLinked history
  constructor
  · rintro ⟨w,c,h,accepted⟩
    have link := chain.linked i c h
    have bounds := Links.bounded chain link.2.2
    have inside := checked accepted
    rw [roundTrip link.1,roundTrip key.2,roundTrip bounds] at inside
    exact ⟨c,h,inside⟩
  · rintro ⟨c,h,inside⟩
    have link := chain.linked i c h
    have bounds := Links.bounded chain link.2.2
    refine ⟨_,c,h,realize (represent _) (represent _) (represent _) ?_⟩
    rwa [roundTrip link.1,roundTrip key.2,roundTrip bounds]

theorem iffUnused (history : Indexed a s ix) (key : positive m) :
    (∃ i w, permits ix m i w) ↔ vacant s a m := by
  simp only [ownerIff history key]
  exact (indexAgreement history).absent m key

theorem noWitness (history : Indexed a s ix) (key : positive m) (used : ¬vacant s a m) :
    ¬∃ i w, permits ix m i w := mt (iffUnused history key).mp used

theorem oneWitness (history : Indexed a s ix) (key : positive m)
    {x y} (p : permits ix m i x) (q : permits ix m j y) : i = j ∧ agrees x y := by
  have ij := (indexAgreement history).unique m i j
    ((ownerIff history key i).mp ⟨_,p⟩) ((ownerIff history key j).mp ⟨_,q⟩)
  subst j
  obtain ⟨b,h,low⟩ := p
  obtain ⟨c,g,high⟩ := q
  have same := Option.some.inj (h.symm.trans g)
  subst c
  exact ⟨rfl,unique low high⟩

theorem unusedHasUnique (history : Indexed a s ix) (key : positive m)
    (absent : vacant s a m) :
    ∃ i w, permits ix m i w ∧ ∀ j v, permits ix m j v → i = j ∧ agrees w v := by
  obtain ⟨i,w,h⟩ := (iffUnused history key).mpr absent
  exact ⟨i,w,h,fun j v => oneWitness history key h⟩

theorem dichotomy (history : Indexed a s ix) (key : positive m) :
    ((∃ i w, permits ix m i w) ∧ ¬∃ i, Links.Entry ix i m) ∨
    ((∃ i, Links.Entry ix i m) ∧ ¬∃ i w, permits ix m i w) := by
  rw [iffUnused history key,Links.parity history key]
  by_cases free : vacant s a m
  · exact Or.inl ⟨free,not_not_intro free⟩
  exact Or.inr ⟨free,free⟩

def fromRows (t : Trace) : Aux :=
  ⟨linkAt t intervalRow lowDifference,linkAt t intervalRow highDifference,
   lowBits t,highBits t,lastFlag t⟩

theorem dataRows {K t} (h : IntervalRows K t) :
    Accept (lowKey t) (atMarker t) (highKey t) (fromRows t) :=
  ⟨h.low,h.high,h.first,h.flag,h.sum,h.upper⟩

theorem necessaryRows {K t} (h : IntervalRows K t) :
    agrees (fromRows t) (encode (lowKey t) (atMarker t) (highKey t)) :=
  forcedWitness (dataRows h)

theorem terminalExact {K t} (h : IntervalRows K t) :
    lastFlag t = 1 ↔ amount (highKey t) = 0 :=
  flagExact (dataRows h)

end Ghost.Borrow

#print axioms Ghost.Borrow.represent
#print axioms Ghost.Borrow.roundTrip
#print axioms Ghost.Borrow.ownerIff
#print axioms Ghost.Borrow.iffUnused
#print axioms Ghost.Borrow.noWitness
#print axioms Ghost.Borrow.oneWitness
#print axioms Ghost.Borrow.unusedHasUnique
#print axioms Ghost.Borrow.dichotomy
#print axioms Ghost.Borrow.dataRows
#print axioms Ghost.Borrow.necessaryRows
#print axioms Ghost.Borrow.terminalExact
