import MixedSupply

namespace Ghost.DataFlow

open Ghost.Opening (Holder Use Verified FeeAccepted nodeReserve gasData nodePurpose)
open Ghost.PrivateSettlement (Labels)

def fromUse (labels : Labels) (a : Use) (ref : Nat) : Close :=
  ⟨labels.name a.input,labels.mark a.win.slot,a.packet.byte nodePurpose,
    BitVec.ofNat 160 a.packet.recipient,a.packet.fee,ref⟩

variable {K : Opening.Hash} {a b : Use} {labels : Labels} {ref other base : Nat}
  {xs : List Holder} {p q u v : Ledger} {room : Nat} {r : Block}

theorem purpose (ok : Verified K a) (data : a.kind = .dataV2) :
    ((fromUse labels a ref).purpose = 1 ∧
      a.packet.publicAt Opening.dataRoute 46 = Opening.proofRelease) ∨
    ((fromUse labels a ref).purpose = 2 ∧
      a.packet.publicAt Opening.dataRoute 46 = Opening.proofRevoke) := by
  obtain ⟨act,x,t⟩ := a
  cases act with
  | coin => contradiction
  | release =>
    change Opening.DataVerified K x t Opening.nodeRelease at ok
    exact .inl ⟨ok.2.1,Opening.releasePurpose ok.2.1⟩
  | revoke =>
    change Opening.DataVerified K x t Opening.nodeRevoke at ok
    exact .inr ⟨ok.2.1,Opening.revokePurpose ok.2.1⟩

theorem packet (a : Use) (labels : Labels) (ref : Nat) :
    (fromUse labels a ref).fee =
      amount (published (a.packet.publicAt Opening.dataRoute) 143) ∧
    (fromUse labels a ref).verifier = BitVec.ofNat 160
      (readBE (published (a.packet.publicAt Opening.dataRoute) 123) 20) := by
  have eq := (Opening.amountFields a.packet).2.2.2
  rw [eq.1,eq.2]
  exact ⟨rfl,rfl⟩

theorem dataFee (data : a.kind = .dataV2) (ok : FeeAccepted a ref base) :
    (fromUse labels a ref).burn base = Opening.burn a ref base ∧
    (fromUse labels a ref).tip base = Opening.tip a ref base ∧
    (fromUse labels a ref).forfeit = a.forfeit ∧
    a.packet.fee = Quote.pageFee ref gasData := by
  have gas : a.gas = gasData := by simp [Use.gas,data]
  have price := ok.window
  simp only [Opening.quote,Opening.basePart,gas,Opening.price] at price
  refine ⟨?_,?_,?_,?_⟩
  · simp [fromUse,Close.burn,Opening.burn,gas]
  · simp [fromUse,Close.tip,Close.burn,Opening.tip,Opening.burn,gas]
  · simp [fromUse,Close.forfeit,Use.forfeit,data]
  · rw [Quote.computed]
    exact price.symm

theorem fromVerified (ok : Verified K a) (data : a.kind = .dataV2)
    (fee : FeeAccepted a ref r.base) (gas : gasData ≤ room)
    (current : PrivateSettlement.belongs (PrivateSettlement.current q.coin
      (row r room (.close (fromUse labels a ref)))) q.coin.bases.length ref) :
    permitted q r room (fromUse labels a ref) ∧ a.packet.out = 0 ∧ a.change = 0 := by
  have agree := dataFee (labels := labels) data fee
  obtain ⟨zero,empty,_⟩ := Opening.dataReserveSettlement ok fee data
  have enough := (Opening.budget ok).2.2.1
  simp only [Use.debit,data] at enough
  refine ⟨⟨?_,gas,current,agree.2.2.2,?_,?_⟩,zero,empty⟩
  · rcases purpose (ref := ref) (labels := labels) ok data with h | h
    · exact .inl h.1
    · exact .inr h.1
  · rw [agree.1]
    exact fee.covered
  · change a.packet.fee ≤ nodeReserve
    omega

theorem sameOpening (va : Verified K a) (vb : Verified K b) (same : a.input = b.input) :
    (fromUse labels a ref).marker = (fromUse labels b other).marker ∧
    (fromUse labels a ref).label = (fromUse labels b other).label :=
  ⟨congrArg labels.mark (Opening.sameSlot va vb same),congrArg labels.name same⟩

theorem usedRefused {c : Close}
    (valid : Valid q) (spentBefore : c.label ∈ q.files.used ∨ c.marker ∈ q.files.markers) :
    one xs p q r room (.close c) = none := by
  cases yes : one xs p q r room (.close c) with
  | none => rfl
  | some u =>
    have last := (taken yes).2.2.1
    rw [Item.fileMove,cannotRepeat valid.files spentBefore] at last
    contradiction

theorem releaseOrRevoke {s : Block} {n : Nat} {parent : Ledger}
    (va : Verified K a) (vb : Verified K b) (same : a.input = b.input)
    (yes : one xs p q r room (.close (fromUse labels a ref)) = some u)
    (ok : Valid v) (later : Keeps u v) :
    one xs parent v s n (.close (fromUse labels b other)) = none := by
  have old := (spent (taken yes).2.2.1).2.1
  have h := (sameOpening (labels := labels) (ref := ref) (other := other) va vb same).1
  apply usedRefused ok
  exact .inr (h ▸ later.files.marked _ old)

theorem coinReplay {s : Block} {n next newer : Nat} {parent : Ledger}
    (va : Verified K a) (vb : Verified K b) (same : a.input = b.input)
    (yes : one xs p q r room (.coin (.reveal (PrivateSettlement.fromUse labels a next ref))) = some u)
    (later : Keeps u v) :
    one xs parent v s n (.coin (.reveal (PrivateSettlement.fromUse labels b newer other))) = none := by
  have old := (NoteStock.recorded (taken yes).2.1).2.1
  have h := (PrivateSettlement.sameInput (labels := labels) va vb same next newer ref other).1
  have prior : (PrivateSettlement.fromUse labels b newer other).marker ∈ v.coin.book.markers :=
    h ▸ later.coins.marked _ old
  unfold one
  split
  · rw [Item.coinMove,PrivateSettlement.delta,PrivateSettlement.Withdrawal.changeOp,
      NoteStock.markerTaken prior]
    rfl
  · rfl

#print axioms purpose
#print axioms packet
#print axioms dataFee
#print axioms fromVerified
#print axioms sameOpening
#print axioms usedRefused
#print axioms releaseOrRevoke
#print axioms coinReplay

end Ghost.DataFlow
