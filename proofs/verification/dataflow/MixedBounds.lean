import MixedLedger

namespace Ghost.DataFlow

open Ghost.Opening (Holder gasData nodeReserve)
open Ghost.PrivateSettlement (Job Snapshot Bounded)

variable {xs : List Holder} {p q u : Ledger} {room : Nat} {a : Item} {r : Block} {c : Close}

theorem gasAndFees (ok : admits xs p q r room a) :
    a.gas ≤ room ∧ a.fee = tip r.base a + burn r.base a := by
  have enough := PrivateSettlement.coversGas (r := row r room a) ok.2
  have split := PrivateSettlement.feeSplit (r := row r room a) ok.2
  cases a with
  | coin j => exact ⟨enough,split⟩
  | store _ _ _ _ _ => exact ⟨enough,split⟩
  | close c =>
    obtain ⟨_,⟨_,h,_,_,le,_⟩⟩ := ok.1
    exact ⟨h,(Nat.sub_add_cancel le).symm⟩

theorem releasedExactly (ok : permitted q r room c) :
    nodeReserve = c.tip r.base + (c.burn r.base + c.forfeit) := by
  obtain ⟨_,_,_,_,low,high⟩ := ok
  unfold Close.tip Close.forfeit
  omega

theorem priceFits {ref : Nat} (fit : ref < 2^128) :
    Bundle.charge ref gasData < Bundle.modulus := by
  have small : Bundle.price ref ≤ 2^130 := by unfold Bundle.price; omega
  have unit : Bundle.basePart ref gasData ≤ gasData * 2^130 :=
    Nat.mul_le_mul_left _ small
  have allowance (b : Nat) : Bundle.nominal b ≤ b + 1 := by
    unfold Bundle.nominal
    split <;> omega
  have upper := Nat.add_le_add unit
    (Nat.le_trans (allowance _) (Nat.add_le_add unit (Nat.le_refl 1)))
  exact Nat.lt_of_le_of_lt upper (by decide +kernel)

theorem headerBase (hdr : fits xs q r) : r.base < 2^128 := by
  rw [hdr.2.2.2]
  exact hdr.2.2.1.2.2.2

theorem acceptedFile (small : Bounded q.coin) (hdr : fits xs q r)
    (ok : permitted q r room c) :
    Quote.nodeAccepts (PrivateSettlement.current q.coin (row r room (.close c)))
      q.coin.bases.length gasData c.fee r.base := by
  obtain ⟨_,_,inside,eq,low,high⟩ := ok
  apply Quote.nodeOfAccepted (by decide : 0 < gasData)
    (priceFits (small.reference (r := row r room (.close c)) (headerBase hdr) _))
    (Nat.lt_of_le_of_lt high (by decide +kernel))
  constructor
  · apply (Quote.inclusionCover (by decide : 0 < gasData)).mpr
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)) low
  · rcases inside with h | ⟨prev,h⟩
    · exact Or.inl (eq.trans (congrArg (fun ref => Quote.pageFee ref gasData) h))
    · exact Or.inr ⟨prev,eq.trans (congrArg (fun ref => Quote.pageFee ref gasData) h)⟩

theorem projected {j : Job} (hdr : fits xs q r)
    (yes : one xs p q r room (.coin j) = some u) :
    ∃ s, PrivateSettlement.step xs q.coin (row r room (.coin j)) = some s ∧
      s.book = u.coin.book := by
  obtain ⟨⟨_,ok⟩,visit,_⟩ := taken yes
  have allowed : PrivateSettlement.permits xs q.coin (row r room (.coin j)) :=
    ⟨hdr.1,hdr.2.1,hdr.2.2.1,hdr.2.2.2,ok⟩
  refine ⟨PrivateSettlement.post q.coin (row r room (.coin j)) u.coin.book,?_,rfl⟩
  rw [PrivateSettlement.step,if_pos allowed]
  change NoteStock.edit q.coin.book (PrivateSettlement.delta j) = _ at visit
  simp only [row,Item.cash,visit,Option.map_some]

theorem acceptedCoin {w : PrivateSettlement.Withdrawal}
    (small : Bounded q.coin) (hdr : fits xs q r)
    (yes : one xs p q r room (.coin (.reveal w)) = some u) :
    Quote.nodeAccepts (PrivateSettlement.current q.coin (row r room (.coin (.reveal w))))
      q.coin.bases.length Opening.gasCoin w.fee r.base ∧
      w.out < 2^96 ∧ w.fee < 2^96 ∧ w.change.amount < 2^96 := by
  obtain ⟨_,visit,_⟩ := projected hdr yes
  exact PrivateSettlement.acceptedByNode small visit rfl

theorem sameHeader (yes : one xs p q r room a = some u) :
    u.coin.parent = q.coin.parent ∧ u.coin.bases = q.coin.bases := by
  rw [(taken yes).2.2.2]
  exact ⟨rfl,rfl⟩

theorem sameBounds (small : Bounded q.coin) (hdr : fits xs q r)
    (yes : one xs p q r room a = some u) : Bounded u.coin := by
  constructor
  · have visit := (taken yes).2.1
    cases a with
    | coin j =>
      obtain ⟨s,ok,eq⟩ := projected hdr yes
      rw [← eq]
      exact (small.next ok).coins
    | store _ _ _ _ _ | close _ =>
      have eq : q.coin.book = u.coin.book := Option.some.inj visit
      rw [← eq]
      exact small.coins
  · rw [(sameHeader yes).2]
    exact small.prices

#print axioms gasAndFees
#print axioms releasedExactly
#print axioms priceFits
#print axioms headerBase
#print axioms acceptedFile
#print axioms projected
#print axioms acceptedCoin
#print axioms sameHeader
#print axioms sameBounds

end Ghost.DataFlow
