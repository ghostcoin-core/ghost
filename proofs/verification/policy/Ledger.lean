import Action

namespace Ghost.Escrow

-- Only the three counters touched by escrow accounting. A policy
-- reveal's independent reveal fee is outside the slot-opening helper.
structure Book where
  incoming : Nat
  outgoing : Nat
  held : Nat
  deriving DecidableEq, Repr

def Book.fits (b : Book) :=
  b.incoming < 2^256 ∧ b.outgoing < 2^256 ∧ b.held < 2^256

def enter (b : Book) (s : Slot) : Book :=
  ⟨b.incoming,b.outgoing+s.locked,b.held+s.locked⟩

def post (b : Book) (s : Slot) (r : Request) : Book :=
  ⟨b.incoming+r.returned,b.outgoing,b.held-r.amount s⟩

inductive Ledger : Slot → Book → List Request → Slot → Book → Prop
  | done (s b) : Ledger s b [] s b
  | more {s b r rs u c} (allowed : enabled s r)
      (reserve : r.amount s ≤ b.held) (room : b.incoming + r.returned < 2^256)
      (tail : Ledger (step s r) (post b s r) rs u c) :
      Ledger s b (r::rs) u c

variable {s u : Slot} {rs : List Request} {b c : Book}

theorem follows (h : Ledger s b rs u c) : Trace s rs u := by
  induction h with
  | done => exact .done _
  | more allowed _ _ _ ih => exact .more allowed ih

theorem boundsHeld (h : Ledger s b rs u c) (valid : b.fits) : c.fits := by
  induction h with
  | done => exact valid
  | @more s b r rs u c _ _ room _ ih =>
    exact ih ⟨room, valid.2.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) valid.2.2⟩

theorem otherSlots (h : Ledger s b rs u c) (others : Nat)
    (established : b.held = others + s.remaining) : c.held = others + u.remaining := by
  induction h with
  | done => exact established
  | @more s b r rs u c allowed _ _ _ ih =>
    have eq := (effects allowed).remaining
    apply ih
    simp only [post]
    omega

theorem reposted (h : Ledger s b rs u c) :
    c.incoming = b.incoming + (rs.map Request.returned).sum ∧ c.outgoing = b.outgoing := by
  induction h with
  | done => simp
  | @more s b r rs u c _ _ _ _ ih =>
    simp only [post,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem reconciled (v : Valid s) (h : Ledger s b rs u c) :
    c.held + (rs.map Request.payout).sum + (rs.map Request.returned).sum +
      (rs.map Request.charge).sum + (u.forfeited-s.forfeited) = b.held := by
  have exactReserve : c.held + s.remaining = b.held + u.remaining := by
    clear v
    induction h with
    | done => rfl
    | @more s b r rs u c allowed reserve _ _ ih =>
      have eq := (effects allowed).remaining
      simp only [post] at ih
      omega
  have eq := completeHistory v (follows h)
  omega

-- For an initially funded slot, every unit remains, is paid out, is
-- charged to an action, is forfeited or returns exactly once to total_in.
theorem balanceSheet (v : Valid (initial s)) (h : Ledger (initial s) (enter b s) rs u c) :
    c.held = b.held + u.remaining ∧
    c.outgoing = b.outgoing + s.locked ∧
    c.incoming = b.incoming + u.recommitted ∧
    c.held + u.paid + u.debits + u.forfeited + (c.incoming-b.incoming) =
      b.held + s.locked := by
  have slots := otherSlots h b.held rfl
  obtain ⟨credit,original⟩ := reposted h
  have history := follows h
  have remaining := (survives v history).balance
  have issued := (unchangedOwner history).2.2.2
  have delivered := (measured history).2.1
  simp only [enter,initial,Balanced] at credit original remaining issued delivered
  omega

theorem noCreation (funded : b.outgoing + s.locked ≤ b.incoming)
    (v : Valid (initial s)) (h : Ledger (initial s) (enter b s) rs u c) :
    let before := b.incoming - b.outgoing + b.held
    let after := c.incoming - c.outgoing + c.held
    c.outgoing ≤ c.incoming ∧
    after + u.paid + u.debits + u.forfeited = before := by
  obtain ⟨_,outgoing,incoming,eq⟩ := balanceSheet v h
  dsimp only
  omega

end Ghost.Escrow

#print axioms Ghost.Escrow.follows
#print axioms Ghost.Escrow.boundsHeld
#print axioms Ghost.Escrow.otherSlots
#print axioms Ghost.Escrow.reposted
#print axioms Ghost.Escrow.reconciled
#print axioms Ghost.Escrow.balanceSheet
#print axioms Ghost.Escrow.noCreation
