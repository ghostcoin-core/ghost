import Withdrawals

namespace Ghost.Opening
open Journal

-- A connected chain of actual change spends. The position at each link
-- comes from that very withdrawal. Holds and retries contribute nothing.
inductive Connected (K : Hash) : Withdrawal → List Withdrawal → Nat → Prop
  | last (p) (h : OutputRows K p.item) : Connected K p [] p.item.change
  | more {p q rest left tree path}
      (link : Follow K p.item q.item p.place tree path)
      (next : Connected K q rest left) : Connected K p (q::rest) left

def payouts (xs : List Withdrawal) := (xs.map (fun p => p.item.packet.out)).sum
def tips (xs : List Withdrawal) := (xs.map Withdrawal.reward).sum
def removedFunds (xs : List Withdrawal) := (xs.map Withdrawal.consumed).sum

theorem oneWithdrawal {K x} (ok : Withdrawal.valid K x) :
    x.item.input.value =
      x.item.packet.out + x.reward + x.consumed + x.item.change := by
  have step := (feeSplit ok.1 ok.2).2.2
  unfold Withdrawal.reward Withdrawal.consumed Terms.removed
  omega

theorem linkedSeries {K p rest left} (links : Connected K p rest left)
    (valid : ∀ x ∈ p::rest, Withdrawal.valid K x) :
    p.item.input.value = payouts (p::rest) + tips (p::rest) + removedFunds (p::rest) + left := by
  induction links with
  | last x h =>
    have first := oneWithdrawal (valid x List.mem_cons_self)
    simpa [payouts,tips,removedFunds] using first
  | @more p q rest left tree path link next ih =>
    have one := oneWithdrawal (valid p List.mem_cons_self)
    have tail := ih (fun x hx => valid x (List.mem_cons_of_mem p hx))
    have carries := (consumesChange link).2.2.2.2
    simp only [payouts,tips,removedFunds,List.map_cons,List.sum_cons] at tail ⊢
    omega

/-- From the original debit through any number of linked successor
    spends. A series is projected to these withdrawals on one branch.
    Unrelated successful withdrawals are outside this series. -/
theorem fromDeposit {K w f xs r a ops fp path} {p : Withdrawal} {rest left}
    (checks : CallsChecked K w ((a::ops).map Operation.call))
    (start : Backed (funds f) xs r) (cover : Covered xs f (a::ops))
    (deposit : a.call.request = .deposit p.item.kind
      (originalLeaf K a.terms p.item.kind fp))
    (success : (a.call.execute f).2 = true)
    (funding : Funded K a.terms fp p.item a.call.position path)
    (retained : withdrawals f (a::ops) = p::rest)
    (links : Connected K p rest left) :
    let wins := withdrawals f (a::ops)
    let debit := payouts wins + tips wins + volume retiredBy f (a::ops) + left
    (funds (a.call.execute f).1).accounts a.terms.sender + debit =
      (funds f).accounts a.terms.sender ∧
    (funds (a.call.execute f).1).incoming = (funds f).incoming + debit ∧
    debit = p.item.input.value := by
  have head := checks a.call List.mem_cons_self
  have locked := openDeposit head start cover.1 deposit success funding
  have valid := eligibleSeries checks cover
  rw [retained] at valid
  have series := linkedSeries links valid
  have gross := (budget funding.member.proof).1
  dsimp only
  rw [← removedSeries,retained]
  unfold removedFunds at series
  rw [← series,← gross]
  exact ⟨locked.1,locked.2.1,rfl⟩

theorem paidAccounts {K w f xs ops r}
    (checks : CallsChecked K w (ops.map Operation.call))
    (start : Backed (funds f) xs r) (cover : Covered xs f ops) (who : Holder) :
    (funds (lastFrame f ops)).accounts who + volume (fun o => contributed o who) f ops =
    (funds f).accounts who + ((withdrawals f ops).map (fun x => x.earn who)).sum := by
  rw [receivedSeries]
  exact allAccounts checks start cover who

end Ghost.Opening
#print axioms Ghost.Opening.oneWithdrawal
#print axioms Ghost.Opening.linkedSeries
#print axioms Ghost.Opening.fromDeposit
#print axioms Ghost.Opening.paidAccounts
