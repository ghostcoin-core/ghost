import GoCoreProofs
import TotalPolicy

namespace Ghost.TotalWords

open Ghost.Escrow (Slot Request Valid enabled)
open Ghost.CodeProofs.Go

def fields (s : Slot) : GoEscrowSlot :=
  ⟨s.active,s.nonce,s.remaining,s.locked,s.paid,s.recommitted,s.debits,s.forfeited⟩

def kind : Request → EscrowOp
  | .pay x => .pay x
  | .recommit x => .recommit x
  | .debit _ _ x => .debit x
  | .close => .close

-- The caller checks these two fields separately from the debit helper.
def current (s : Slot) : Request → Prop
  | .debit n e _ => n = s.nonce ∧ e = s.remaining
  | _ => True

theorem slotStart (s : Slot) :
    go_OpenEscrowSlot s.locked = .ok (fields (Escrow.initial s)) ↔
    0 < s.locked ∧ s.locked < Escrow.amountBound := by
  have v : VMax = 2^96 - 1 := by decide
  simp [go_OpenEscrowSlot, v, Escrow.amountBound, fields, Escrow.initial]
  omega

theorem slotSettled (s : Slot) :
    fields (Escrow.settle s) = go_EscrowSlot_closeIfEmpty (fields s) := by
  by_cases h : s.remaining = 0 <;>
    simp [go_EscrowSlot_closeIfEmpty, go_EscrowSlot_close, Escrow.settle, fields, h]

theorem slotWidth (s : Slot) (v : Valid s) : s.remaining < U256_MOD :=
  Nat.lt_trans (Escrow.individualBounds v).1 (by decide : Escrow.amountBound < U256_MOD)

theorem payStep (s : Slot) (v : Valid s) (x : Nat) (ok : enabled s (.pay x)) :
    go_PayEscrowSlot (fields s) x = .ok (fields (Escrow.step s (.pay x))) := by
  obtain ⟨live,le,lo⟩ := ok
  change x ≤ s.remaining at le
  change 1 ≤ x at lo
  have range := Escrow.noWrap v (r := .pay x) ⟨live,le,lo⟩
  have sum := u256Add_eq (Nat.lt_trans range.2.2.2.1 (by decide : 2^96 < U256_MOD))
  simp only [Request.amount] at sum
  rw [Escrow.step, slotSettled]
  simp [go_PayEscrowSlot, fields, live, go_EscrowSlot_take,
    Nat.not_lt.mpr lo, Nat.not_lt.mpr le, u256Sub_eq le (slotWidth _ v), sum, Escrow.move]

theorem returnStep (s : Slot) (v : Valid s) (x : Nat) (ok : enabled s (.recommit x)) :
    go_RecommitEscrowSlot (fields s) x = .ok (fields (Escrow.step s (.recommit x))) := by
  obtain ⟨live,le,lo⟩ := ok
  change x ≤ s.remaining at le
  change 1 ≤ x at lo
  have range := Escrow.noWrap v (r := .recommit x) ⟨live,le,lo⟩
  have sum := u256Add_eq (Nat.lt_trans range.2.2.2.2.1 (by decide : 2^96 < U256_MOD))
  simp only [Request.amount] at sum
  rw [Escrow.step, slotSettled]
  simp [go_RecommitEscrowSlot, fields, live, go_EscrowSlot_take,
    Nat.not_lt.mpr lo, Nat.not_lt.mpr le, u256Sub_eq le (slotWidth _ v), sum, Escrow.move]

theorem debitStep (s : Slot) (v : Valid s) (n e x : Nat) (ok : enabled s (.debit n e x)) :
    go_DebitEscrowSlot (fields s) x = .ok (fields (Escrow.step s (.debit n e x))) := by
  have live := ok.1
  have le : x ≤ s.remaining := ok.2.1
  have low : s.nonce < GO_U64_MAX := ok.2.2.2.2.2
  have range := Escrow.noWrap v ok
  have sum := u256Add_eq (Nat.lt_trans range.2.2.2.2.2.1 (by decide : 2^96 < U256_MOD))
  simp only [Request.amount] at sum
  rw [Escrow.step, slotSettled]
  simp [go_DebitEscrowSlot, fields, live, go_EscrowSlot_take, Nat.ne_of_lt low,
    Nat.not_lt.mpr le, u256Sub_eq le (slotWidth _ v), sum, Escrow.move]

theorem closeStep (s : Slot) (v : Valid s) (ok : enabled s .close) :
    go_CloseEscrowSlot (fields s) = .ok (fields (Escrow.step s .close)) := by
  have range := Escrow.noWrap v ok
  have sum := u256Add_eq (Nat.lt_trans range.2.2.2.2.2.2 (by decide : 2^96 < U256_MOD))
  simp only [Request.amount] at sum
  simp [go_CloseEscrowSlot, fields, ok.1, go_EscrowSlot_close, sum, Escrow.step,
    Escrow.settle, Escrow.move]

theorem slotStep (s : Slot) (v : Valid s) (r : Request) (ok : enabled s r) :
    current s r ∧ applyEscrowOp (fields s) (kind r) = .ok (fields (Escrow.step s r)) := by
  cases r with
  | pay x => exact ⟨trivial,payStep s v x ok⟩
  | recommit x => exact ⟨trivial,returnStep s v x ok⟩
  | debit n e x => exact ⟨⟨ok.2.2.2.1,ok.2.2.2.2.1⟩,debitStep s v n e x ok⟩
  | close => exact ⟨trivial,closeStep s v ok⟩

#print axioms slotStart
#print axioms slotSettled
#print axioms slotWidth
#print axioms payStep
#print axioms returnStep
#print axioms debitStep
#print axioms closeStep
#print axioms slotStep

end Ghost.TotalWords
