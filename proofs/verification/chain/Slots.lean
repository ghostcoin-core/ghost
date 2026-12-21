import Combined

namespace Ghost.Supply

open Ghost.Escrow
open Ghost.Opening (Holder Wallets credit sumCredit)

variable {xs : List Holder} {s : State} {pool : Book} {slots : Slots}

def replacePool (s : State) (pool : Book) (slots : Slots) := {s with pool, slots}

theorem newSlot (start : Safe xs s) {key : Nat} {entry : Slot}
    (fresh : key ∉ keys s.slots) (ok : Valid (initial entry))
    (cover : s.pool.outgoing + entry.locked ≤ s.pool.incoming)
    (room : s.pool.held + entry.locked < 2^256) :
    Unchanged xs s (replacePool s (enter s.pool entry) (⟨key, initial entry⟩ :: s.slots)) := by
  have change := Change.lock fresh ok cover room
  have eq := conserved start.backed change
  refine ⟨?_, Nat.le_refl _, fullBacking start.backed change⟩
  simp only [stock, replacePool]
  omega

inductive Distribute (entry : Slot) : Request → Nat → Nat → Prop
  | pay (n) : Distribute entry (.pay n) n 0
  | replace (n) : Distribute entry (.recommit n) 0 0
  | close : Distribute entry .close 0 entry.remaining
  | act (a : Action) (checked : Checked entry a) :
      Distribute entry a.request a.tip a.burn

theorem distributed {entry r amount fee} (valid : Valid entry)
    (d : Distribute entry r amount fee) :
    r.payout + r.charge + Request.lost entry r = amount + fee := by
  cases d with
  | pay => rfl
  | replace => rfl
  | close => rfl
  | act a checked =>
    have h := (feesExact valid checked).1
    simp only [Action.request, Request.payout, Request.charge, Request.lost]
    omega

def disburse (s : State) (pool : Book) (slots : Slots) (who : Holder) (amount fee : Nat) :
    State := ⟨credit s.accounts who amount, pool, slots, s.retired + fee⟩

theorem fromSlot {pre suf : Slots} {b : Book} {key : Nat} {entry : Slot}
    {r : Request} {who : Holder} {amount fee lost : Nat} {wallets : Wallets}
    (start : Safe xs ⟨wallets, b, pre ++ ⟨key,entry⟩ :: suf, lost⟩)
    (ok : enabled entry r) (room : b.incoming + r.returned < 2^256)
    (inBook : who ∈ xs) (d : Distribute entry r amount fee) :
    let before := State.mk wallets b (pre ++ ⟨key,entry⟩ :: suf) lost
    let after := pre ++ ⟨key,step entry r⟩ :: suf
    Unchanged xs before (disburse before (post b entry r) after who amount fee) := by
  have change := Change.apply (pre := pre) (suf := suf) (marker := key) ok room
  have eq := conserved start.backed change
  dsimp only at eq
  have v : Valid entry := start.backed.valid ⟨key,entry⟩
    (List.mem_append_right _ List.mem_cons_self)
  have split := distributed v d
  have deposit := sumCredit start.distinct inBook wallets amount
  refine ⟨?_, Nat.le_add_right .., fullBacking start.backed change⟩
  simp only [stock, disburse]
  omega

end Ghost.Supply

#print axioms Ghost.Supply.newSlot
#print axioms Ghost.Supply.distributed
#print axioms Ghost.Supply.fromSlot
