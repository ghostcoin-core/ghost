import Money
import Receipt

namespace Ghost.Opening
open Journal

structure Terms where
  sender : Holder
  miner : Holder
  value : Nat
  reference : Nat
  base : Nat

def Terms.locked (o : Terms) : Kind → Nat
  | .coinV2 => o.value
  | .dataV2 => nodeReserve

def destination (u : Use) : Holder := BitVec.ofNat 160 u.packet.recipient

theorem destinationExact (u : Use) : (destination u).toNat = u.packet.recipient := by
  have range : u.packet.recipient < 2^160 := fieldBound u.packet nodeRecipient 20
  rw [destination,BitVec.toNat_ofNat,Nat.mod_eq_of_lt range]

-- Read the current balance at each credit. In particular the tip phase
-- cannot reuse a balance read before the recipient phase.
def lines (o : Terms) (r : Request) (m : Money) (phase : Phase) : List Line :=
  match r, phase with
  | .deposit k _, .creditTotal => [.deposit (storeWord (m.incoming + o.locked k))]
  | .deposit k _, .debitSender => decrease m.accounts o.sender (o.locked k)
  | .spend u, .debitTotal => [.spend (storeWord (m.outgoing + u.debit))]
  | .spend u, .payRecipient => increase m.accounts (destination u) u.packet.out
  | .spend u, .tipMiner => increase m.accounts o.miner (tip u o.reference o.base)
  | _, _ => []

def settle (o : Terms) (r : Request) (m : Money) : Program → Money
  | [] => m
  | (phase,_) :: rest => settle o r (m.apply (lines o r m phase)) rest

-- Correspondence is required only for the money writes of the retained
-- call. Its other journal entries must not add extra balance or total edits.
def Posted (o : Terms) (c : Call) (m : Money) : Program → Prop
  | [] => True
  | (phase,_) :: rest =>
    let moves := lines o c.request m phase
    (c.other phase).filterMap movement = moves ∧ Posted o c (m.apply moves) rest

theorem markerSilent (u : Use) :
    movement (.put (.storage u.win.slot) 1) = none := by
  have account : u.win.slot.1 = Spend.coinAccount ∨ u.win.slot.1 = Spend.dataAccount := by
    obtain ⟨a,_,_⟩ := u
    cases a <;> first | exact .inl rfl | exact .inr rfl
  have a : u.win.slot ≠ counterIn := by
    intro eq
    rw [eq] at account
    exact account.elim counterKeys.2.1 counterKeys.2.2.1
  have b : u.win.slot ≠ counterOut := by
    intro eq
    rw [eq] at account
    exact account.elim counterKeys.2.2.2.1 counterKeys.2.2.2.2
  simp [movement,a,b]

theorem traceMoney (c : Call) (p : Phase) :
    (c.set.effects.writes p).filterMap movement = (c.other p).filterMap movement := by
  change (c.set.ops p ++ c.other p).filterMap movement = _
  rw [List.filterMap_append]
  have h : (c.set.ops p).filterMap movement = [] := by
    cases p <;> first | rfl | skip
    cases h : c.request with
    | deposit => simp [Call.set,h,Request.use,WriteSet.ops]
    | spend u =>
      simp [Call.set,h,Request.use,WriteSet.ops]
      exact markerSilent u
  rw [h,List.nil_append]

theorem orderedRun {o c f p} (ok : Posted o c (funds f) p) :
    funds (f.apply (Journal.published p c.set.effects)) =
    settle o c.request (funds f) p := by
  induction p generalizing f with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨phase,why⟩ := pair
    have step := (fundsApplied f (c.set.effects.writes phase)).trans
      (by rw [traceMoney,ok.1])
    change funds (f.apply (c.set.effects.writes phase ++ Journal.published rest c.set.effects)) = _
    rw [applyAppend,ih,step]
    · rfl
    · rw [step]
      exact ok.2

theorem posted {o c f} (h : Posted o c (funds f) c.request.program)
    (ok : (c.execute f).2 = true) :
    funds (c.execute f).1 = settle o c.request (funds f) c.request.program := by
  rw [callOutcome] at ok
  rw [executedCall,ok,if_pos rfl]
  exact orderedRun h

theorem rejectedFunds {c : Call} {f} (h : (c.execute f).2 = false) :
    funds (c.execute f).1 = funds f := by rw [failedCall h]

end Ghost.Opening
#print axioms Ghost.Opening.destinationExact
#print axioms Ghost.Opening.markerSilent
#print axioms Ghost.Opening.traceMoney
#print axioms Ghost.Opening.orderedRun
#print axioms Ghost.Opening.posted
#print axioms Ghost.Opening.rejectedFunds
