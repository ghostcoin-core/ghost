import PairedLists

namespace Ghost.Confirmation

def allowance (n m txBytes receiptBytes : Nat) :=
  shape n m && decide (txBytes ≤ maxListBytes) && decide (receiptBytes ≤ maxListBytes)

def permitted (b : Body) :=
  allowance b.txs.length b.receipts.length (b.txs.map Blob.size).sum (b.receipts.map Blob.size).sum

theorem allowedIff (b : Body) (txs : ∀ t ∈ b.txs, 0 < t.size)
    (receipts : ∀ r ∈ b.receipts, 0 < r.size) :
    permitted b = true ↔ shape b.txs.length b.receipts.length = true ∧
      fits maxListBytes b.txs = true ∧ fits maxListBytes b.receipts = true := by
  simp [permitted,allowance,fitsIff,and_assoc]
  intro _
  exact ⟨fun ⟨a,b⟩ => ⟨txs,a,receipts,b⟩,fun ⟨_,a,_,b⟩ => ⟨a,b⟩⟩

theorem bodyFirst (o : Codec) (h : Header) (sent : Nat) (b : Body)
    (sizes : b.txs.length ≠ b.receipts.length ∨ b.txs = [] ∨ b.txs.length > maxItems) :
    checkPair o h sent b = .failed .body := by
  have no : shape b.txs.length b.receipts.length = false := by
    rw [Bool.eq_false_iff,Ne,shapeIff]
    unfold maxItems at sizes
    rcases sizes with diff | empty | extra
    · simp [diff]
    · simp [empty]
    · omega
  rw [checkPair,no]
  rfl

theorem rootOrder (o : Codec) (sent : Nat) (b : Body) (x y : Nat)
    (counts : shape b.txs.length b.receipts.length = true)
    (txs : fits maxListBytes b.txs = true) (receipts : fits maxListBytes b.receipts = true)
    (wrong : o.root b.txs ≠ x) :
    checkPair o ⟨some (x,y)⟩ sent b = .failed .transactions := by
  simp [checkPair,counts,txs,receipts,wrong,pass,need]

theorem completeLists (o : Codec) (sent : Nat) (b : Body) (i : Nat)
    (counts : shape b.txs.length b.receipts.length = true)
    (txs : legal b.txs) (receipts : legal b.receipts) (unique : sole o.digest sent b.txs i) :
    ∃ tx receipt, b.txs[i]? = some tx ∧ b.receipts[i]? = some receipt ∧
      checkPair o ⟨some (o.root b.txs,o.root b.receipts)⟩ sent b = .ok ⟨i,tx,receipt⟩ := by
  obtain ⟨len,low,high⟩ := (shapeIff ..).mp counts
  obtain ⟨tx,atTx,_⟩ := unique.1
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atTx
  have inReceipt : i < b.receipts.length := len ▸ bound
  have cell := List.getElem?_eq_getElem inReceipt
  refine ⟨tx,_,atTx,cell,(pairIff ..).mpr ?_⟩
  exact ⟨len,low,high,txs,receipts,rfl,unique,atTx,cell⟩

end Ghost.Confirmation

#print axioms Ghost.Confirmation.allowedIff
#print axioms Ghost.Confirmation.bodyFirst
#print axioms Ghost.Confirmation.rootOrder
#print axioms Ghost.Confirmation.completeLists
