import Postings

namespace Ghost.Opening
open Journal

def Money.locked (m : Money) (o : Terms) (k : Kind) : Money :=
  ⟨m.incoming + o.locked k,m.outgoing,debit m.accounts o.sender (o.locked k)⟩

def Money.paid (m : Money) (o : Terms) (u : Use) : Money :=
  ⟨m.incoming,m.outgoing + u.debit,credit (credit m.accounts (destination u) u.packet.out)
      o.miner (tip u o.reference o.base)⟩

def Money.plus (m : Money) (a : Holder) (v : Nat) :=
  m.apply (increase m.accounts a v)

theorem depositOrder (o : Terms) (m : Money) (k : Kind) (d : Digest) :
    settle o (.deposit k d) m (Request.program (.deposit k d)) =
      ({m with incoming := (storeWord (m.incoming + o.locked k)).toNat} : Money).apply
        (decrease m.accounts o.sender (o.locked k)) := by
  cases k <;> simp only [Request.program,coinDeposit,dataDeposit,settle,lines,
    Money.apply,List.foldl_cons,List.foldl_nil,Money.post]

theorem spendOrder {K u} (ok : Verified K u) (o : Terms) (m : Money) :
    settle o (.spend u) m (Request.program (.spend u)) =
      let base : Money := {m with outgoing := (storeWord (m.outgoing + u.debit)).toNat}
      (base.plus (destination u) u.packet.out).plus o.miner (tip u o.reference o.base) := by
  obtain ⟨a,p,t⟩ := u
  cases a with
  | coin => rfl
  | release =>
    change DataVerified K p t nodeRelease at ok
    have z := ok.2.2.1
    simp only [Request.program,Use.kind,dataSpend,settle,lines,Money.plus,Use.debit,z,
      increase,if_pos,Money.apply,List.foldl_cons,List.foldl_nil,Money.post]
  | revoke =>
    change DataVerified K p t nodeRevoke at ok
    have z := ok.2.2.1
    simp only [Request.program,Use.kind,dataSpend,settle,lines,Money.plus,Use.debit,z,
      increase,if_pos,Money.apply,List.foldl_cons,List.foldl_nil,Money.post]

theorem paidTwice (o : Terms) (m : Money) (u : Use) (a : Holder) :
    (m.paid o u).accounts a =
      m.accounts a + (if a = destination u then u.packet.out else 0) +
      (if a = o.miner then tip u o.reference o.base else 0) :=
  creditTwice m.accounts (destination u) o.miner u.packet.out (tip u o.reference o.base) a

theorem depositExact (o : Terms) (m : Money) (k : Kind) (d : Digest)
    (fits : m.incoming + o.locked k < 2^256)
    (account : m.accounts o.sender < 2^256) :
    settle o (.deposit k d) m (Request.program (.deposit k d)) = m.locked o k := by
  rw [depositOrder,wordExact fits]
  exact decreased {m with incoming := m.incoming + o.locked k} _ _ account

theorem spendExact {K u} (ok : Verified K u) (o : Terms) (m : Money)
    (counter : m.outgoing + u.debit < 2^256)
    (receiver : m.accounts (destination u) + u.packet.out < 2^256)
    (miner : credit m.accounts (destination u) u.packet.out o.miner +
      tip u o.reference o.base < 2^256) :
    settle o (.spend u) m (Request.program (.spend u)) = m.paid o u := by
  rw [spendOrder ok]
  let base : Money := {m with outgoing := m.outgoing + u.debit}
  simp only [wordExact counter]
  have pay : base.plus (destination u) u.packet.out =
      {base with accounts := credit m.accounts (destination u) u.packet.out} :=
    increased base _ _ receiver
  change (base.plus (destination u) u.packet.out).plus _ _ = _
  rw [pay]
  exact increased {base with accounts := credit m.accounts (destination u) u.packet.out}
    o.miner _ miner

end Ghost.Opening
#print axioms Ghost.Opening.depositOrder
#print axioms Ghost.Opening.spendOrder
#print axioms Ghost.Opening.paidTwice
#print axioms Ghost.Opening.depositExact
#print axioms Ghost.Opening.spendExact
