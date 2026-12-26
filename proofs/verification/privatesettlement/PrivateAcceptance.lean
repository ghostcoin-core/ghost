import PrivateJob

namespace Ghost.PrivateSettlement

open Ghost.Opening (Holder gasCoin)
open Ghost.GasFees (reserve)
open Ghost.ValueFlow (Block)
open Ghost.NoteStock (Book)

variable {xs : List Holder} {q u : Snapshot} {r : Row} {w : Withdrawal}

theorem admitted (yes : step xs q r = some u) :
    permits xs q r ∧ NoteStock.edit q.book (delta r.job) = some u.book ∧
    u = post q r u.book := by
  rw [step] at yes
  split at yes
  next h =>
    cases e : NoteStock.edit q.book (delta r.job) with
    | none => simp [e] at yes
    | some b =>
      rw [e,Option.map_some] at yes
      cases yes
      exact ⟨h,rfl,rfl⟩
  · contradiction

theorem acceptedPrice (ok : admissible xs q r (.reveal w)) :
    Quote.accepted (current q r) q.bases.length gasCoin w.fee r.base := by
  obtain ⟨_,_,inside,equal,cover⟩ := ok
  constructor
  · apply (Quote.inclusionCover (by decide : 0 < gasCoin)).mpr
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)) cover
  · rcases inside with h | ⟨prev,h⟩
    · exact Or.inl (equal.trans (congrArg (fun ref => Quote.pageFee ref gasCoin) h))
    · exact Or.inr ⟨prev,equal.trans (congrArg (fun ref => Quote.pageFee ref gasCoin) h)⟩

theorem boundedQuote (ok : admissible xs q r (.reveal w))
    (fits : Bundle.charge (current q r (Bundle.windowStart q.bases.length)) gasCoin < Bundle.modulus)
    (width : w.fee < Bundle.modulus) :
    Quote.nodeAccepts (current q r) q.bases.length gasCoin w.fee r.base :=
  Quote.nodeOfAccepted (by decide) fits width (acceptedPrice ok)

theorem coversGas (ok : admissible xs q r r.job) : cost r.job ≤ r.limit := by
  generalize r.job = j at ok ⊢
  cases j with
  | quiet => exact Nat.zero_le _
  | reveal w => exact ok.2.1
  | commit payer nonce label o u =>
    obtain ⟨_,_,_,_,yes,room,_⟩ := ok
    have bound := (GasFees.accepted.mp yes).gasRoom
    have eq := (GasFees.gasIdentity room).2.2.2.2.1
    simp only [cost]
    omega

theorem feeSplit (ok : admissible xs q r r.job) :
    paid r.job = gratuity r.base r.job + loss r.base r.job := by
  generalize r.job = j at ok ⊢
  cases j with
  | quiet => rfl
  | reveal w =>
    obtain ⟨_,_,_,_,cover⟩ := ok
    exact (Nat.sub_add_cancel cover).symm
  | commit payer nonce label o u =>
    obtain ⟨_,_,_,_,yes,_⟩ := ok
    exact GasFees.exactFee (GasFees.accepted.mp yes).baseBound u

theorem header (yes : step xs q r = some u) :
    r.base = Quote.child q.parent ∧ cost r.job ≤ r.limit ∧
    paid r.job = gratuity r.base r.job + loss r.base r.job := by
  obtain ⟨_,_,range,base,ok⟩ := (admitted yes).1
  exact ⟨base.trans (Quote.childAgreement range.1).symm,coversGas ok,feeSplit ok⟩

theorem commitAction {payer : Holder} {nonce label : Nat} {o : GasFees.Offer} {usage : GasFees.Usage}
    (producer : r.miner ∈ xs) (ok : admissible xs q r (.commit payer nonce label o usage)) :
    Block xs q.state (writes r.miner r.base (.commit payer nonce label o usage))
      (applyJob r.miner r.base q.state (.commit payer nonce label o usage)) := by
  obtain ⟨src,_,_,_,yes,room,funds,bound,_⟩ := ok
  have p : ValueFlow.Posted xs (reserve q.state payer o) (ValueFlow.deposit true payer o.value)
      (Supply.privateDeposit (reserve q.state payer o) payer o.value) :=
    .deposit src funds bound
  have prog := ValueFlow.Program.more p (.done _)
  rw [List.append_nil] at prog
  exact .paid src producer (GasFees.accepted.mp yes) room prog

theorem recognized (yes : step xs q r = some u) (sound : NoteStock.Sound q.book)
    (funds : q.state.pool.outgoing + NoteStock.balance q.book.live ≤ q.state.pool.incoming) :
    Block xs q.state (writes r.miner r.base r.job) (applyJob r.miner r.base q.state r.job) := by
  obtain ⟨⟨producer,_,_,_,ok⟩,visit,_⟩ := admitted yes
  generalize r.job = j at ok visit ⊢
  cases j with
  | quiet => exact .unmetered (.done _)
  | commit payer nonce label o usage => exact commitAction producer ok
  | reveal w =>
    obtain ⟨recipient,_,_,_,cover⟩ := ok
    have backstop := NoteStock.covered sound visit
    change w.out + w.fee ≤ NoteStock.balance q.book.live + 0 at backstop
    have balance : q.state.pool.outgoing + (w.out + w.fee) ≤ q.state.pool.incoming := by omega
    exact .release recipient producer balance (Nat.sub_add_cancel cover).symm

#print axioms admitted
#print axioms acceptedPrice
#print axioms boundedQuote
#print axioms coversGas
#print axioms feeSplit
#print axioms header
#print axioms commitAction
#print axioms recognized

end Ghost.PrivateSettlement
