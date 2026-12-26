import MixedOrder

namespace Ghost.DataFlow

open Ghost.Opening (Holder)

structure Receipt where
  gas : Nat
  cumulative : Nat
  charged : Nat
  burned : Nat
  paid : Nat
  purpose : Nat
  verifier : Holder
  deriving DecidableEq, Repr

def notice : Item → Nat × Holder
  | .close c => (c.purpose,c.verifier)
  | _ => (0,0)

def stub (r : Block) (start : Nat) (a : Item) : Receipt :=
  ⟨a.gas,start+a.gas,a.fee,burn r.base a,tip r.base a,(notice a).1,(notice a).2⟩

def receipts (r : Block) : Nat → List Item → List Receipt
  | _, [] => []
  | start, a :: as => stub r start a :: receipts r (start+a.gas) as

variable {xs : List Holder} {p q u : Ledger} {r : Block} {as bs : List Item} {a : Item}

theorem sequenceBills (r : Block) (start : Nat) (as bs : List Item) :
    receipts r start (as ++ bs) = receipts r start as ++ receipts r (start + used as) bs := by
  induction as generalizing start with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append,receipts,receipts,ih,List.cons_append,Nat.add_assoc]
    rfl

theorem receiptTotals (r : Block) (start : Nat) (as : List Item) :
    let billed := receipts r start as
    billed.length = as.length ∧ (billed.map Receipt.gas).sum = used as ∧
    (billed.map Receipt.charged).sum = fees as ∧ (billed.map Receipt.burned).sum = burned r as ∧
    (billed.map Receipt.paid).sum = tips r as ∧
    billed.map (fun s => (s.purpose,s.verifier)) = as.map notice := by
  induction as generalizing start with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons a as ih =>
    obtain ⟨len,gas,pay,fire,tip,events⟩ := ih (start+a.gas)
    dsimp only [receipts]
    simp only [List.length_cons,List.map_cons,List.sum_cons,len,gas,pay,fire,tip,events]
    exact ⟨True.intro,rfl,rfl,rfl,rfl,rfl⟩

theorem receiptAt (r : Block) (as bs : List Item) (a : Item) :
    (receipts r 0 (as ++ a :: bs))[as.length]? = some (stub r (used as) a) := by
  rw [sequenceBills,Nat.zero_add,receipts]
  have count := (receiptTotals r 0 as).1
  rw [List.getElem?_append_right (Nat.le_of_eq count)]
  simp [count]

theorem paidThrough (valid : Valid q) (yes : step xs q r = some u)
    (atIndex : r.items = as ++ a :: bs) :
    ∃ t, many xs q r q r.limit as = some t ∧ Valid t ∧
      admits xs q t r (r.limit - used as) a ∧
      used as + a.gas ≤ r.limit ∧ a.fee = tip r.base a + burn r.base a ∧
      (receipts r 0 r.items)[as.length]? = some (stub r (used as) a) := by
  obtain ⟨hdr,v,visit,_⟩ := formed yes
  rw [atIndex] at visit
  obtain ⟨t,first,ok,left,right⟩ := prefixEffect valid hdr visit
  rw [many] at right
  cases h : one xs q t r (r.limit - used as) a with
  | none => simp [h] at right
  | some w =>
    have permission := (taken h).1
    obtain ⟨gas,split⟩ := gasAndFees permission
    have bound := left.inRange
    exact ⟨t,first,ok,permission,by omega,split,by rw [atIndex,receiptAt]⟩

theorem headerReceipt (valid : Valid q) (yes : step xs q r = some u) :
    (receipts r 0 r.items).length = r.items.length ∧
    ((receipts r 0 r.items).map Receipt.gas).sum = u.coin.parent.used ∧
    ((receipts r 0 r.items).map Receipt.charged).sum =
      ((receipts r 0 r.items).map Receipt.paid).sum + ((receipts r 0 r.items).map Receipt.burned).sum := by
  obtain ⟨head,_,_,cut,_⟩ := totals valid yes
  obtain ⟨len,gas,charge,burn,tip,_⟩ := receiptTotals r 0 r.items
  rw [head,charge,burn,tip]
  exact ⟨len,gas,cut⟩

#print axioms sequenceBills
#print axioms receiptTotals
#print axioms receiptAt
#print axioms paidThrough
#print axioms headerReceipt

end Ghost.DataFlow
