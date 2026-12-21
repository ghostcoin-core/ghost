import Presentation
import ConfirmHistory

namespace Ghost.Display
open Opening Journal

structure Payment where
  tx : List Nat
  leaf : Digest

structure Roots where
  transactions : Digest
  receipts : Digest

def Roots.slot (roots : Roots) (i : TxIndex) : Selected :=
  ⟨roots.transactions,roots.receipts,i⟩

structure Protocol where
  K : Hash
  H : Hash
  read : Decode
  roots : Block → Roots

def Identifies (H : Hash) (pay : Payment) (p : Pair) :=
  H p.tx = H pay.tx ∧ p.issued.item.kind = .coinV2 ∧
  (record p.issued.item p.issued.location).leaf = pay.leaf

def Evidence (z : Protocol) (pay : Payment) (b : Block) :=
  ∃ i p, Identifies z.H pay p ∧ Included z.K z.H z.read ((z.roots b).slot i) p

structure Trail (z : Protocol) (pay : Payment) (old : Status) (rs : List Round) : Prop where
  initial : ∀ x, old = some x → Evidence z pay x
  accepted : ∀ r ∈ rs, ∀ x, Checked x r → Evidence z pay x

/-- Link current block roots to the currently selected execution.
    Paths from the browser and local execution may differ. -/
def Executed (z : Protocol) (b : Block) (f : Frame Notice) (cs : List Call) :=
  ∀ i p, Included z.K z.H z.read ((z.roots b).slot i) p →
    ∃ q, Included z.K z.H z.read ((z.roots b).slot i) q ∧ q.entry z.H ∈ notices f cs ∧
      pairwiseBound z.H p.txPath q.txPath ∧ pairwiseBound z.H p.receiptPath q.receiptPath

variable {z : Protocol} {pay : Payment} {old : Status} {rs : List Round}
  {b : Block} {f : Frame Notice} {cs : List Call}

theorem backed (checked : Trail z pay old rs) (shown : observe old rs = some b) :
    Evidence z pay b := grounded checked.initial checked.accepted shown

theorem inclusion (checked : Trail z pay old rs) (shown : observe old rs = some b)
    (localRun : Executed z b f cs) :
    ∃ i p, Identifies z.H pay p ∧
      Presented z.K z.H z.read f cs ((z.roots b).slot i) p := by
  obtain ⟨i,p,idp,inc⟩ := backed checked shown
  exact ⟨i,p,idp,inc,localRun i p inc⟩

theorem success {H pay p} (idp : Identifies H pay p) :
    p.entry H = (word (H pay.tx),.payment (record p.issued.item p.issued.location)
      p.issued.item.packet.recipient p.issued.item.packet.out) := by
  simp only [Pair.entry,Issued.outcome,Request.notice,idp.1,idp.2.1]

theorem retained (checked : Trail z pay old rs) (shown : observe old rs = some b)
    (localRun : Executed z b f cs) :
    ∃ p : Pair, (record p.issued.item p.issued.location).leaf = pay.leaf ∧
      (word (z.H pay.tx), Notice.payment (record p.issued.item p.issued.location)
        p.issued.item.packet.recipient p.issued.item.packet.out) ∈ notices f cs := by
  obtain ⟨_,p,idp,pres⟩ := inclusion checked shown localRun
  exact ⟨p,idp.2.2,success idp ▸ retainedProof pres⟩

theorem paidOnce {w} (checked : Trail z pay old rs) (shown : observe old rs = some b)
    (localRun : Executed z b f cs) (ok : CallsChecked z.K w cs)
    (watch : ∀ p, Identifies z.H pay p → w.raw (p.issued.item.input.slot z.K))
    (bind : ∀ p, Identifies z.H pay p → Agrees z.H p.tx pay.tx) :
    ∃ p : Pair, p.tx = pay.tx ∧ (record p.issued.item p.issued.location).leaf = pay.leaf ∧
      p.entry z.H ∈ notices f cs ∧
      let slot := p.issued.item.input.slot z.K
      f.view.get (.storage slot) = 0 ∧ (charges f cs).count slot = 1 ∧
        (receipts f cs).1.view.get (.storage slot) ≠ 0 := by
  obtain ⟨_,p,idp,pres⟩ := inclusion checked shown localRun
  exact ⟨p,bind p idp idp.1,idp.2.2,retainedProof pres,witnessedOnce ok pres (watch p idp)⟩

theorem positionAndSize (checked : Trail z pay old rs) (shown : observe old rs = some b)
    (progress : advances z.read) :
    ∃ p : Pair, Identifies z.H pay p ∧ p.txPath.length + p.receiptPath.length ≤ 40 ∧
      p.issued.location.global ≠ nodeNoGlobalPosition ∧
      p.issued.location.global / 2^32 = p.issued.location.tree ∧
      p.issued.location.global % 2^32 = p.issued.location.position := by
  obtain ⟨_,p,idp,inc⟩ := backed checked shown
  have fmt := locationFormat (inc.1.2.1 idp.2.1)
  exact ⟨p,idp,pairBound progress inc,fmt.1,fmt.2.1,fmt.2.2.1⟩

end Ghost.Display

#print axioms Ghost.Display.backed
#print axioms Ghost.Display.inclusion
#print axioms Ghost.Display.success
#print axioms Ghost.Display.retained
#print axioms Ghost.Display.paidOnce
#print axioms Ghost.Display.positionAndSize
