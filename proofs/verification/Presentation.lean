import Included
import Interval

namespace Ghost.Opening
open Journal

theorem unpackWord {a b} (eq : word a = word b) : a = b := by
  have left : amount (digestNat a) < 2^256 := byteBound (digestBound a) 32 (by decide)
  have right : amount (digestNat b) < 2^256 := byteBound (digestBound b) 32 (by decide)
  have same := congrArg BitVec.toNat eq
  simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right] at same
  funext i
  apply Fin.ext
  have e := (readDigit _ 32 (digestBound a) i.val i.isLt).symm
  unfold amount at same
  rw [same,readDigit _ 32 (digestBound b) i.val i.isLt] at e
  simpa only [digestNat,dif_pos i.isLt] using e

def Pair.entry (H : Hash) (p : Pair) : Item :=
  (word (H p.tx),p.issued.outcome)

theorem entrySlot {K H read s p} (a : Included K H read s p) :
    (p.entry H).2.slot = some (p.issued.item.input.slot K) := by
  rw [← charged a.1.1]
  change (Request.notice p.issued.location (.spend p.issued.item)).slot = _
  obtain ⟨c,packet,trace⟩ := p.issued.item
  cases c <;> rfl

/-- The selected branch supplies a locally executed record at the
    requested position. The claimant may present different proof lists.
    This is the explicit bridge from the header to the execution model. -/
def Presented (K H : Hash) (read : Decode) (f : Frame Notice) (cs : List Call)
    (s : Selected) (p : Pair) :=
  Included K H read s p ∧ ∃ localPair,
    Included K H read s localPair ∧ localPair.entry H ∈ notices f cs ∧
    pairwiseBound H p.txPath localPair.txPath ∧ pairwiseBound H p.receiptPath localPair.receiptPath

theorem retainedProof {K H read f cs s p}
    (a : Presented K H read f cs s p) : p.entry H ∈ notices f cs := by
  obtain ⟨ap,q,aq,mem,tx,receipt⟩ := a
  have both := samePair ap aq tx receipt
  have eq : p.entry H = q.entry H := by rw [Pair.entry,Pair.entry,both.1,both.2]
  exact eq.symm ▸ mem

theorem witnessedOnce {K H read f cs s p w} (ok : CallsChecked K w cs)
    (a : Presented K H read f cs s p) (seen : w.raw (p.issued.item.input.slot K)) :
    let slot := p.issued.item.input.slot K
    f.view.get (.storage slot) = 0 ∧
    (charges f cs).count slot = 1 ∧
    (receipts f cs).1.view.get (.storage slot) ≠ 0 := by
  let slot := p.issued.item.input.slot K
  have mem : slot ∈ charges f cs :=
    List.mem_filterMap.mpr ⟨p.entry H,retainedProof a,entrySlot a.1⟩
  have counted := List.count_pos_iff.mpr mem
  have bound := chargeLimit ok f slot
  have occupied := (receiptAgreement ok f seen).mpr (.inr mem)
  refine ⟨?_,show (charges f cs).count slot = 1 by omega,occupied⟩
  have total := markerExact ok f seen
  rw [← oneCharge] at total
  apply Classical.byContradiction
  intro used
  simp only [Spend.used,if_neg used,if_neg occupied] at total
  have empty : (charges f cs).count slot = 0 :=
    Nat.add_left_cancel (show 1 + (charges f cs).count slot = 1 + 0 from total)
  exact Nat.ne_of_gt counted empty

theorem samePresentedInput {K H read f cs s t p q w} (ok : CallsChecked K w cs)
    (a : Presented K H read f cs s p) (b : Presented K H read f cs t q)
    (eq : p.issued.item.input = q.issued.item.input) :
    H p.tx = H q.tx ∧ p.issued.outcome = q.issued.outcome := by
  have left := entrySlot a.1
  have right := entrySlot b.1
  rw [← eq] at right
  have same := sameTopic (chargeLimit ok f (p.issued.item.input.slot K))
    (retainedProof a) (retainedProof b) left right
  exact ⟨unpackWord (congrArg Prod.fst same),congrArg Prod.snd same⟩

theorem samePresentedBytes {K H read f cs s t p q w} (ok : CallsChecked K w cs)
    (a : Presented K H read f cs s p) (b : Presented K H read f cs t q)
    (eq : p.issued.item.input = q.issued.item.input) (bind : Agrees H p.tx q.tx) :
    p.tx = q.tx ∧ p.issued.outcome = q.issued.outcome := by
  have same := samePresentedInput ok a b eq
  exact ⟨bind same.1,same.2⟩

end Ghost.Opening
#print axioms Ghost.Opening.unpackWord
#print axioms Ghost.Opening.entrySlot
#print axioms Ghost.Opening.retainedProof
#print axioms Ghost.Opening.witnessedOnce
#print axioms Ghost.Opening.samePresentedInput
#print axioms Ghost.Opening.samePresentedBytes
