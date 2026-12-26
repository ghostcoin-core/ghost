import BindingChecked
import BindingCached

namespace Ghost.BindingFlow.Sample
open Ghost.Opening (totalOf)
open Ghost.BlockSettlement (cost records entry)

theorem found {xs : List Account} (distinct : (xs.map Account.address).Nodup)
    (a : Account) (here : a ∈ xs) : find xs a.address = a := by
  induction xs with
  | nil => simp at here
  | cons b bs ih =>
    simp only [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp here with same | tail
    · subst b
      simp [find]
    · have different : b.address ≠ a.address := by
        intro eq
        exact distinct.1 (List.mem_map.mpr ⟨a,tail,eq.symm⟩)
      simpa [find,different] using ih distinct.2 tail

variable {x : Observation}

theorem parentTotal (ok : Agrees x) :
    totalOf (initial x).accounts (keys x) = (x.before.map Account.amount).sum := by
  unfold totalOf keys
  rw [List.map_map]
  congr 1
  exact List.map_congr_left (fun a here => by
    simp [Function.comp,initial,found ok.funded.safe.distinct a here])

theorem observedTotal (ok : Agrees x) :
    (x.after.map Account.amount).sum + x.used * x.base =
      (x.before.map Account.amount).sum + x.reward := by
  rw [ok.accounts,ok.used,←parentTotal ok]
  have eq := finalBalances ok.admitted ok.funded x.reward
  simpa [accountRows,keys,totalOf,Function.comp] using eq

theorem observedNonces (ok : Agrees x) (a : Account) (here : a ∈ x.before) :
    ∃ b ∈ x.after, b.address = a.address ∧ b.key = a.key ∧ b.scheme = a.scheme ∧
      b.nonce = a.nonce + sent a.address (entries x) := by
  refine ⟨_,accountDelta ok a here,rfl,rfl,rfl,?_⟩
  simp [nonces,found ok.funded.safe.distinct a here]

def encoded (labels : Labels) (t : Ticket) :=
  if t.kind = 0x56 then labels.rootReceipt
  else labels.receipt ⟨t.status == 1,t.cumulative⟩

theorem coded (ok : Agrees x) (labels : Labels) (a : List Row) (before : Nat)
    (part : ∀ r ∈ a, r ∈ entries x) :
    (tickets x.base before a).map (encoded labels) =
      (records before (rows x.base a)).map labels.receipt := by
  induction a generalizing before with
  | nil => rfl
  | cons r a ih =>
    have gasEq := exactCharge x.base (gasRoom ok.admitted r (part r (by simp))).2
    have rest := ih (before + charge r) (fun t h => part _ (List.mem_cons_of_mem _ h))
    rw [tickets,List.map_cons,rest]
    simp only [rows,List.map_cons,records,entry,gasEq]
    rfl

theorem observedReceipts (ok : Agrees x) (labels : Labels) :
    let result := Processor.process {}
      (body labels (digest x) (root x) x.base (entries x))
    result.failure = none ∧ result.out.gas = x.used ∧
    result.out.receipts = x.receipts.map (encoded labels) ∧ result.out.logs = [] := by
  refine ⟨processorSuccess labels x.base ok.admitted,?_⟩
  rw [(run labels x.base ok.admitted).1,ok.used,ok.receipts,receiptRows,List.map_cons,
    coded ok labels (entries x) _ (fun _ h => h)]
  exact ⟨rfl,rfl,rfl⟩

theorem ticketSlot (ok : Agrees x) {a b : List Row} {r : Row}
    (split : entries x = a ++ r :: b) :
    x.receipts[a.length + 1]? =
      some ⟨0x57,1,charge r,due a + charge r,GasFees.price (offer x.base r.order)⟩ := by
  have index (a : List Row) (before : Nat) (h : ∀ t ∈ a, t ∈ entries x) :
      (tickets x.base before (a ++ r :: b))[a.length]? =
        some ⟨0x57,1,charge r,before + due a + charge r,GasFees.price (offer x.base r.order)⟩ := by
    induction a generalizing before with
    | nil => simp [tickets,due,rescueCount]
    | cons t ts ih =>
      have costEq := exactCharge x.base (gasRoom ok.admitted t (h t (by simp))).2
      have head := exactGas ok.admitted x.base (t :: ts) h
      have tail : ∀ q ∈ ts, q ∈ entries x := fun _ mem => h _ (List.mem_cons_of_mem _ mem)
      have rest := exactGas ok.admitted x.base ts tail
      change cost (transfer x.base t) + BlockSettlement.gas (rows x.base ts) = due (t :: ts) at head
      rw [costEq,rest] at head
      simp only [List.cons_append,List.length_cons,tickets,List.getElem?_cons_succ,
        ih _ tail,←head,Nat.add_assoc]
  rw [ok.receipts,receiptRows,split,List.getElem?_cons_succ]
  simpa using index a 0 (fun q h => split.symm ▸ List.mem_append_left _ h)

#print axioms found
#print axioms parentTotal
#print axioms observedTotal
#print axioms observedNonces
#print axioms coded
#print axioms observedReceipts
#print axioms ticketSlot

end Ghost.BindingFlow.Sample
