import BundleNetwork
import Limits

namespace Ghost.Grouped
open Bundle

structure Prepared (σ : Type) where
  packet : Opening.Packet
  result : Attempt σ

variable {σ : Type} {xs : List (Prepared σ)} {beta height : Nat} {refs : Nat → Nat}

def Quote (refs : Nat → Nat) (height beta : Nat) (x : Prepared σ) :=
  ∀ p, x.result = .success p → p.amount = x.packet.fee ∧
    ∃ h, choose refs height firstGas x.packet.fee h ∧ p.reference = refs h ∧
      covered (refs h) firstGas beta

def quoted (refs : Nat → Nat) (height beta : Nat) (xs : List (Prepared σ)) :=
  ∀ x ∈ xs, Quote refs height beta x

def effects : List (Prepared σ) → List Opening.Packet
  | [] => []
  | ⟨x,.success _⟩ :: tail => x :: effects tail
  | _ :: tail => effects tail

def sumField (f : Opening.Packet → Nat) (xs : List Opening.Packet) := (xs.map f).sum

theorem subsequence (xs : List (Prepared σ)) : (effects xs).Sublist (xs.map Prepared.packet) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    rcases x with ⟨x,_|_|_⟩
    · exact .cons₂ _ ih
    · exact .cons _ ih
    · exact .cons _ ih

theorem count (xs : List (Prepared σ)) :
    (effects xs).length = (payments (xs.map Prepared.result)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨x,_|_|_⟩ <;> simp only [effects,List.map_cons,payments,List.length_cons,ih]

theorem fromSuccess {p : Payment σ} (mem : p ∈ payments (xs.map Prepared.result)) :
    ∃ x ∈ xs, x.result = .success p := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have more (h : p ∈ payments (xs.map Prepared.result)) : ∃ y ∈ x :: xs, y.result = .success p := by
      obtain ⟨y,m,r⟩ := ih h
      exact ⟨y,List.mem_cons_of_mem _ m,r⟩
    rcases x with ⟨x,_|_|_⟩
    · rcases List.mem_cons.mp mem with eq|later
      · exact ⟨_,List.mem_cons_self,congrArg Attempt.success eq.symm⟩
      exact more later
    · exact more mem
    · exact more mem

theorem prices (h : quoted refs height beta xs) :
    validPayments beta (payments (xs.map Prepared.result)) := by
  apply fromWindows (refs := refs) (height := height)
  intro p mem
  obtain ⟨x,m,r⟩ := fromSuccess mem
  obtain ⟨fee,win⟩ := h x m _ r
  rw [fee]
  exact win

theorem fees (h : quoted refs height beta xs) :
    sumField Opening.Packet.fee (effects xs) = amounts (payments (xs.map Prepared.result)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih fun y m => h y (List.mem_cons_of_mem _ m)
    rcases x with ⟨x,_|_|_⟩
    · have fee := (h _ List.mem_cons_self _ rfl).1
      simp only [effects,sumField,List.map_cons,List.sum_cons,payments,amounts,fee]
      exact congrArg (x.fee + ·) tail
    · exact tail
    · exact tail

end Ghost.Grouped

#print axioms Ghost.Grouped.subsequence
#print axioms Ghost.Grouped.count
#print axioms Ghost.Grouped.fromSuccess
#print axioms Ghost.Grouped.prices
#print axioms Ghost.Grouped.fees
