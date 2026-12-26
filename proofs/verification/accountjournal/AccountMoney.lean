import AccountTouches
import GasOutcome

namespace Ghost.AccountJournal

open Ghost.Opening (Wallets debit credit updated)

def balances (w : Work) : Wallets := nodeBalance w.journal.values

theorem putBalance (v : Values) (a : Address) (r : Row) (o : Object)
    (active : o.deleted = false) :
    nodeBalance (v.setObj a r o) = updated (nodeBalance v) a o.balance := by
  funext q
  by_cases eq : q = a
  · simp [nodeBalance,eq,setLive v a r o active,updated]
  simp [nodeBalance,updated,eq,nodeLive,Values.setObj,Values.put,alter]

theorem createBalance (j : Journal) (a : Address) :
    nodeBalance (nodeCreate j a).values = nodeBalance j.values := by
  funext q
  cases old : j.now.state.rows a with
  | none =>
    by_cases eq : q = a <;>
      simp [nodeCreate,Journal.values,nodeRecord,nodeBalance,nodeLive,Values.put,alter,eq,old]
    <;> rfl
  | some r =>
    by_cases eq : q = a <;> cases h : r.obj.deleted <;>
      simp [nodeCreate,Journal.values,nodeRecord,nodeBalance,nodeLive,Values.put,
        nodeReset,alter,eq,old,h,Option.filter]
    <;> rfl

theorem ensureBalance (j : Journal) (a : Address) :
    nodeBalance (nodeEnsure j a).values = nodeBalance j.values := by
  unfold nodeEnsure
  split
  · exact createBalance _ _
  rfl

theorem setBalance (j : Journal) (a : Address) (n : Nat) :
    nodeBalance (nodeSet (nodeEnsure j a) a n).values = updated (nodeBalance j.values) a n := by
  obtain ⟨r,hit⟩ := ensured j a
  have active := ((liveIff _ _ _).mp hit).2
  simp only [nodeSet,hit,Option.getD_some]
  exact (putBalance _ a r {r.obj with balance := n} active).trans
    (by rw [ensureBalance])

theorem nonceBalance (w : Work) (a : Address) (n : Nat) :
    balances (nodeWrite w (.nonce a n)) = balances w ∧
      nodeNonce (nodeWrite w (.nonce a n)).journal.values a = n := by
  obtain ⟨r,hit⟩ := ensured w.journal a
  have active := ((liveIff _ _ _).mp hit).2
  have same := putBalance (nodeEnsure w.journal a).values a r {r.obj with nonce := n} active
  have stamp := setLive (nodeEnsure w.journal a).values a r {r.obj with nonce := n} active
  simp only [nodeWrite,nodeOp,nodeSetNonce,hit,Option.getD_some,nodeRecord]
  constructor
  · refine same.trans ?_
    funext q
    unfold balances
    rw [← ensureBalance w.journal a]
    by_cases eq : q = a <;> simp [updated,eq,nodeBalance,hit]
  exact congrArg (fun opt : Option Row => (opt.getD default).obj.nonce) stamp

theorem addWord (w : Work) (a : Address) (n : Nat) (room : balances w a + n < word) :
    balances (nodeWrite w (.add a n)) = credit (balances w) a n := by
  unfold balances at *
  simp only [nodeWrite,nodeOp,nodeAdd]
  split
  next zero =>
    subst n
    have id : credit (nodeBalance w.journal.values) a 0 = nodeBalance w.journal.values := by
      funext q
      by_cases eq : q = a <;> simp [credit,updated,eq]
    rw [id]
    split <;> exact ensureBalance _ _
  next =>
    refine (setBalance w.journal a
      ((nodeBalance (nodeEnsure w.journal a).values a + n) % word)).trans ?_
    rw [ensureBalance,Nat.mod_eq_of_lt room]
    rfl

theorem subWord (w : Work) (a : Address) (n : Nat) (covered : n ≤ balances w a)
    (bound : balances w a < word) :
    balances (nodeWrite w (.sub a n)) = debit (balances w) a n := by
  unfold balances at *
  simp only [nodeWrite,nodeOp,nodeSub]
  split
  next zero =>
    subst n
    refine (ensureBalance w.journal a).trans ?_
    funext q
    by_cases eq : q = a <;> simp [debit,updated,eq]
  next =>
    refine (setBalance w.journal a
      ((nodeBalance (nodeEnsure w.journal a).values a + word - n) % word)).trans ?_
    rw [ensureBalance, show nodeBalance w.journal.values a + word - n =
      nodeBalance w.journal.values a - n + word by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    rfl

end Ghost.AccountJournal

#print axioms Ghost.AccountJournal.putBalance
#print axioms Ghost.AccountJournal.createBalance
#print axioms Ghost.AccountJournal.ensureBalance
#print axioms Ghost.AccountJournal.setBalance
#print axioms Ghost.AccountJournal.nonceBalance
#print axioms Ghost.AccountJournal.addWord
#print axioms Ghost.AccountJournal.subWord
