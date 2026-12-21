import Notices

/- Public balances are read from the frame. Their aggregate is computed
   over a duplicate-free finite set covering the affected accounts.
   Other accounts are proved unchanged separately. -/
namespace Ghost.Opening
open Journal

abbrev Holder := Spend.Address
abbrev Wallets := Holder → Nat

def totalOf (b : Wallets) (xs : List Holder) := (xs.map b).sum

def updated (b : Wallets) (a : Holder) (v : Nat) : Wallets :=
  fun k => if k = a then v else b k

def credit (b : Wallets) (a : Holder) (v : Nat) := updated b a (b a + v)
def debit (b : Wallets) (a : Holder) (v : Nat) := updated b a (b a - v)

theorem totalSplit {xs : List Holder} (uniq : xs.Nodup) {a} (inside : a ∈ xs)
    (b : Wallets) (v : Nat) :
    ∃ rest, totalOf b xs = b a + rest ∧ totalOf (updated b a v) xs = v + rest := by
  induction xs with
  | nil => contradiction
  | cons y xs ih =>
    have ok := List.nodup_cons.mp uniq
    rcases List.mem_cons.mp inside with same|there
    · subst y
      have outside : xs.map (updated b a v) = xs.map b := by
        apply List.map_congr_left
        intro x mem
        exact if_neg (show x ≠ a by intro h; exact ok.1 (h ▸ mem))
      refine ⟨totalOf b xs,?_,?_⟩
      · simp [totalOf]
      · simp only [totalOf,List.map_cons,List.sum_cons,outside]
        simp [updated]
    · obtain ⟨r,s,t⟩ := ih ok.2 there
      have ne : y ≠ a := by intro eq; exact ok.1 (eq.symm ▸ there)
      refine ⟨b y+r,?_,?_⟩
      · change b y + totalOf b xs = _
        omega
      · change updated b a v y + totalOf (updated b a v) xs = _
        rw [show updated b a v y = b y from if_neg ne,t]
        omega

theorem amountWithin {xs : List Holder} (uniq : xs.Nodup) {a} (inside : a ∈ xs)
    (b : Wallets) : b a ≤ totalOf b xs := by
  obtain ⟨r,e,_⟩ := totalSplit uniq inside b 0
  omega

theorem sumCredit {xs : List Holder} (uniq : xs.Nodup) {a} (inside : a ∈ xs)
    (b : Wallets) (v : Nat) :
    totalOf (credit b a v) xs = totalOf b xs + v := by
  obtain ⟨r,e,f⟩ := totalSplit uniq inside b (b a + v)
  unfold credit
  omega

theorem sumDebit {xs : List Holder} (uniq : xs.Nodup) {a} (inside : a ∈ xs)
    (b : Wallets) {v : Nat} (funded : v ≤ b a) :
    totalOf (debit b a v) xs + v = totalOf b xs := by
  obtain ⟨r,e,f⟩ := totalSplit uniq inside b (b a - v)
  unfold debit
  omega

theorem creditTwice (b : Wallets) (to miner : Holder) (out tip : Nat) (who : Holder) :
    credit (credit b to out) miner tip who =
      b who + (if who = to then out else 0) + (if who = miner then tip else 0) := by
  by_cases x : who = to <;> by_cases y : who = miner <;>
    simp_all [credit,updated]

end Ghost.Opening
#print axioms Ghost.Opening.totalSplit
#print axioms Ghost.Opening.amountWithin
#print axioms Ghost.Opening.sumCredit
#print axioms Ghost.Opening.sumDebit
#print axioms Ghost.Opening.creditTwice
