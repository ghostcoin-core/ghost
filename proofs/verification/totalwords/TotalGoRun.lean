import TotalGoSlot

namespace Ghost.TotalWords

open Ghost.Escrow (Slot Request Valid enabled)
open Ghost.CodeProofs.Go

theorem fieldsBalanced (s : Slot) (v : Valid s) : go_EscrowSlot_Balanced (fields s) = true :=
  (go_EscrowSlot_Balanced_iff _).mpr
    ⟨Eq.symm v.balance, Nat.lt_trans v.amount.2 (by decide : Escrow.amountBound < U256_MOD)⟩

theorem slotEnabled (s : Slot) (v : Valid s) (r : Request) (g : GoEscrowSlot)
    (now : current s r) (done : applyEscrowOp (fields s) (kind r) = .ok g) :
    enabled s r := by
  have bal := fieldsBalanced s v
  cases r with
  | pay x =>
    have result := go_PayEscrowSlot_preserves (amount := x) bal done
    exact ⟨result.1,result.2.2.1,result.2.1⟩
  | recommit x =>
    have result := go_RecommitEscrowSlot_preserves (amount := x) bal done
    exact ⟨result.1,result.2.2.1,result.2.1⟩
  | debit n e x =>
    have result := go_DebitEscrowSlot_preserves (debit := x) bal done
    have neq : s.nonce ≠ Escrow.nonceBound - 1 := result.2.1
    have small := v.nonce
    have hi : s.nonce < Escrow.nonceBound - 1 := by omega
    exact ⟨result.1,result.2.2.1,Nat.zero_le _,now.1,now.2,hi⟩
  | close =>
    have result := go_CloseEscrowSlot_preserves bal done
    exact ⟨result.1,Nat.le_refl _,trivial⟩

theorem fieldsStep (s : Slot) (v : Valid s) (r : Request) (g : GoEscrowSlot) :
    (current s r ∧ applyEscrowOp (fields s) (kind r) = .ok g) ↔
    (enabled s r ∧ fields (Escrow.step s r) = g) := by
  constructor
  · rintro ⟨now,done⟩
    have ok := slotEnabled s v r g now done
    exact ⟨ok,Except.ok.inj ((slotStep s v r ok).2.symm.trans done)⟩
  · rintro ⟨ok,rfl⟩
    exact slotStep s v r ok

def guards (s : Slot) : List Request → Prop
  | [] => True
  | r :: rs => current s r ∧ guards (Escrow.step s r) rs

theorem fieldsTrace (s : Slot) (v : Valid s) (rs : List Request) (g : GoEscrowSlot) :
    (guards s rs ∧ runEscrowTrace (fields s) (rs.map kind) = .ok g) ↔
    ∃ u, Escrow.Trace s rs u ∧ fields u = g := by
  induction rs generalizing s with
  | nil =>
    simp only [guards, List.map_nil, runEscrowTrace, true_and, Except.ok.injEq]
    constructor
    · intro h
      exact ⟨s,.done _,h⟩
    · rintro ⟨u,tr,h⟩
      cases tr
      exact h
  | cons r rs ih =>
    rw [guards, List.map_cons, runEscrowTrace]
    constructor
    · rintro ⟨⟨now,later⟩,done⟩
      cases hx : applyEscrowOp (fields s) (kind r) with
      | error e =>
        rw [hx] at done
        contradiction
      | ok u =>
        obtain ⟨ok, rfl⟩ := (fieldsStep s v r u).mp ⟨now,hx⟩
        rw [hx] at done
        obtain ⟨t,tr,h⟩ := (ih _ (Escrow.preserved v ok)).mp ⟨later,done⟩
        exact ⟨t,.more ok tr,h⟩
    · rintro ⟨u,tr,h⟩
      cases tr with
      | more ok tail =>
        obtain ⟨now,first⟩ := slotStep s v r ok
        obtain ⟨later,done⟩ := (ih _ (Escrow.preserved v ok)).mpr ⟨u,tail,h⟩
        rw [first]
        exact ⟨⟨now,later⟩,done⟩

#print axioms fieldsBalanced
#print axioms slotEnabled
#print axioms fieldsStep
#print axioms fieldsTrace

end Ghost.TotalWords
