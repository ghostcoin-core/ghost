import Projected

namespace Ghost.Escrow

def Balanced (s : Slot) :=
  s.locked = s.remaining + s.paid + s.recommitted + s.debits + s.forfeited

def Cleared (s : Slot) : Prop :=
  s.params = 0 ∧ s.actionTag = 0 ∧ s.salt = 0 ∧ s.instruction = 0

def Fits (s : Slot) : Prop :=
  s.policy < 2^160 ∧ s.height < 2^64 ∧ s.time < 2^64 ∧
  s.params < 2^256 ∧ s.actionTag < 2^256 ∧ s.salt < 2^256 ∧ s.instruction < 2^256

structure Valid (s : Slot) : Prop where
  amount : 0 < s.locked ∧ s.locked < amountBound
  balance : Balanced s
  nonce : s.nonce < nonceBound
  live : s.active = decide (0 < s.remaining)
  closed : s.active = false → Cleared s
  widths : Fits s

-- Opening a previously unused marker resets all counters. The out amount,
-- policy, opening clocks and payload are supplied by the accepted reveal.
def initial (s : Slot) : Slot :=
  {s with
    active := true, nonce := 0, remaining := s.locked, paid := 0,
    recommitted := 0, debits := 0, forfeited := 0}

theorem opened {s : Slot} (range : 0 < s.locked ∧ s.locked < amountBound) (fit : Fits s) :
    Valid (initial s) := by
  refine ⟨range,?_,(by decide : 0 < nonceBound),?_,?_,fit⟩
  · simp [initial,Balanced]
  · exact (decide_eq_true range.1).symm
  · intro stop
    contradiction

variable {s : Slot} {r : Request}

theorem accounting (v : Valid s) (e : enabled s r) : Balanced (move s r) := by
  have b := v.balance
  have h := e.2.1
  cases r <;> simp only [Balanced,move,Request.amount] at b h ⊢ <;> omega

theorem movingNonce (v : Valid s) (e : enabled s r) : (move s r).nonce < nonceBound := by
  have bound := v.nonce
  cases r with
  | debit nonce expected x =>
    have space : s.nonce < nonceBound - 1 := e.2.2.2.2.2
    change s.nonce + 1 < nonceBound
    omega
  | _ => exact bound

theorem moveKeeps (s r) : (move s r).locked = s.locked ∧
    (move s r).active = s.active ∧
    (move s r).policy = s.policy ∧
    (move s r).height = s.height ∧ (move s r).time = s.time := by
  cases r <;> simp [move]

theorem moveFits (s r) (h : Fits s) : Fits (move s r) := by
  cases r <;> exact h

theorem validSettle (s : Slot) (amount : 0 < s.locked ∧ s.locked < amountBound)
    (balance : Balanced s) (nonce : s.nonce < nonceBound)
    (active : s.active = true) (fit : Fits s) : Valid (settle s) := by
  unfold settle
  split
  next zero =>
    refine ⟨amount,balance,nonce,?_,fun _ => ⟨rfl,rfl,rfl,rfl⟩,?_⟩
    · simp [zero]
    · have zeroFits : 0 < 2^256 := by decide
      exact ⟨fit.1,fit.2.1,fit.2.2.1,zeroFits,zeroFits,zeroFits,zeroFits⟩
  next positive =>
    refine ⟨amount,balance,nonce,?_,?_,fit⟩
    · rw [active]
      exact (decide_eq_true (Nat.pos_of_ne_zero positive)).symm
    · simp [active]

theorem preserved (v : Valid s) (e : enabled s r) : Valid (step s r) := by
  have stable := moveKeeps s r
  exact validSettle _ (by rw [stable.1]; exact v.amount) (accounting v e) (movingNonce v e)
    (stable.2.1.trans e.1) (moveFits _ _ v.widths)

theorem closedNoAction (off : s.active = false) (r : Request) : ¬enabled s r := by
  intro e
  exact Bool.false_ne_true (off.symm.trans e.1)

theorem individualBounds (v : Valid s) : s.remaining < amountBound ∧ s.paid < amountBound ∧
    s.recommitted < amountBound ∧ s.debits < amountBound ∧ s.forfeited < amountBound := by
  have eq := v.balance
  have hi := v.amount.2
  unfold Balanced at eq
  omega

theorem noWrap (v : Valid s) (e : enabled s r) :
    let x := r.amount s
    x ≤ s.remaining ∧ x < 2^96 ∧ s.remaining - x + x = s.remaining ∧
    s.paid + x < 2^96 ∧ s.recommitted + x < 2^96 ∧
    s.debits + x < 2^96 ∧ s.forfeited + x < 2^96 := by
  have eq := v.balance
  have hi := v.amount.2
  have h := e.2.1
  unfold Balanced at eq
  unfold amountBound at hi
  dsimp only
  omega

end Ghost.Escrow

#print axioms Ghost.Escrow.opened
#print axioms Ghost.Escrow.accounting
#print axioms Ghost.Escrow.movingNonce
#print axioms Ghost.Escrow.moveKeeps
#print axioms Ghost.Escrow.moveFits
#print axioms Ghost.Escrow.validSettle
#print axioms Ghost.Escrow.preserved
#print axioms Ghost.Escrow.closedNoAction
#print axioms Ghost.Escrow.individualBounds
#print axioms Ghost.Escrow.noWrap
