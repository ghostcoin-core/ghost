import AccountCalls
import AccountMoney

namespace Ghost.AccountJournal

def info (v : Values) := (nodeNonce v,v.refund)

theorem ensureInfo (j : Journal) (a : Address) :
    info (nodeEnsure j a).values = info j.values := by
  apply Prod.ext
  · funext q
    change nodeNonce _ _ = nodeNonce _ _
    cases h : j.now.state.rows a with
    | none =>
      by_cases eq : q = a <;>
        simp [nodeNonce,nodeEnsure,nodeCreate,nodeLive,nodeRecord,Values.put,alter,
          Journal.values,eq,h]
      <;> rfl
    | some r =>
      by_cases eq : q = a <;> cases deleted : r.obj.deleted <;>
        simp [nodeNonce,nodeEnsure,nodeCreate,nodeLive,nodeRecord,Values.put,alter,
          Journal.values,eq,h,deleted,nodeReset,Option.filter]
      <;> rfl
  · unfold nodeEnsure
    split
    · unfold nodeCreate
      dsimp only
      split <;> rfl
    rfl

theorem setInfo (j : Journal) (a : Address) (amount : Nat) :
    info (nodeSet (nodeEnsure j a) a amount).values = info j.values := by
  obtain ⟨r,live⟩ := ensured j a
  have active := ((liveIff _ _ _).mp live).2
  have same := setLive (nodeEnsure j a).values a r {r.obj with balance := amount} active
  refine Eq.trans ?_ (ensureInfo j a)
  simp only [nodeSet,live,Option.getD_some]
  apply Prod.ext
  · funext q
    change nodeNonce ((nodeEnsure j a).values.setObj a r {r.obj with balance := amount}) q =
      nodeNonce (nodeEnsure j a).values q
    by_cases eq : q = a
    · simp [nodeNonce,eq,same,live]
    simp [nodeNonce,nodeLive,Values.setObj,Values.put,alter,eq]
  rfl

theorem addInfo (w : Work) (a : Address) (amount : Nat) :
    info (nodeWrite w (.add a amount)).journal.values = info w.journal.values := by
  simp only [nodeWrite,nodeOp,nodeAdd]
  split
  · split <;> exact ensureInfo _ _
  exact setInfo _ _ _

theorem subInfo (w : Work) (a : Address) (amount : Nat) :
    info (nodeWrite w (.sub a amount)).journal.values = info w.journal.values := by
  simp only [nodeWrite,nodeOp,nodeSub]
  split
  · exact ensureInfo _ _
  exact setInfo _ _ _

theorem paidCounter (w : Work) (payer : Address) (o : Ghost.GasFees.Offer) :
    nonceAt (nodePrepaid w payer o) payer = (nonceAt w payer + 1) % gasWord ∧
    (nodePrepaid w payer o).journal.values.refund = w.journal.values.refund := by
  let paid := nodeWrite w (.sub payer (Ghost.GasFees.prepay o))
  have eq : info paid.journal.values = info w.journal.values := subInfo _ _ _
  have nonce : nonceAt paid payer = nonceAt w payer :=
    congrFun (congrArg Prod.fst eq) payer
  have back : info (nodeEnsure paid.journal payer).values = info w.journal.values :=
    (ensureInfo _ _).trans eq
  refine ⟨(nonceBalance paid payer _).2.trans (by rw [nonce]),congrArg Prod.snd back⟩

theorem payInfo (w : Work) (payer beneficiary : Address)
    (o : Ghost.GasFees.Offer) (u : Ghost.GasFees.Usage) :
    info (nodePay w payer beneficiary o u).journal.values = info w.journal.values :=
  (addInfo _ _ _).trans (addInfo _ _ _)

end Ghost.AccountJournal

#print axioms Ghost.AccountJournal.ensureInfo
#print axioms Ghost.AccountJournal.setInfo
#print axioms Ghost.AccountJournal.addInfo
#print axioms Ghost.AccountJournal.subInfo
#print axioms Ghost.AccountJournal.paidCounter
#print axioms Ghost.AccountJournal.payInfo
