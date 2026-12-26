import TotalFrame
import TotalSupply

namespace Ghost.TotalWords

structure View where
  nonce : Option Nat
  balances : Escrow.Book
  hiddenValue : Option Nat
  deriving DecidableEq, Repr

def observe (s : Store) : View :=
  ⟨s.map Account.nonce, book s, (hidden s).map value⟩

def observation (nonce : Option Nat) (b : Escrow.Book) : View :=
  ⟨nonce, b, if b.incoming < b.outgoing then none else some (b.incoming - b.outgoing)⟩

def nextNonce (s : View) : Posting → Nat
  | .take _ => s.nonce.getD 0
  | _ => max 1 (s.nonce.getD 0)

def predict (s : View) (p : Posting) : Bool × View :=
  match ideal s.balances p with
  | none => (false, s)
  | some b => (true, observation (some (nextNonce s p)) b)

def perform (s : Store) (p : Posting) : Bool × View :=
  match action s p with
  | none => (false, observe s)
  | some a => (true, observe (some a))

theorem viewOf (s : Store) :
    observe s = observation (s.map Account.nonce) (book s) := by
  simp only [observation, observe, hiddenResult]

theorem priorNonce (s : Store) : (observe s).nonce.getD 0 = (atAccount s).nonce := by
  cases s <;> rfl

theorem nonceOf (s : Store) (p : Posting) (a : Account) (ok : action s p = some a) :
    nextNonce (observe s) p = a.nonce := by
  cases p <;> simp only [action] at ok <;> simp only [nextNonce, priorNonce]
  · exact (addOk _ _ _ _ ok).2.1.symm
  · exact (addOk _ _ _ _ ok).2.1.symm
  · exact (addOk _ _ _ _ ok).2.1.symm
  · exact (subOk _ _ _ _ ok).2.1.symm

theorem compiledRule (s : Store) (p : Posting) :
    perform s p = predict (observe s) p := by
  have a := actionResult s p
  change _ = match ideal (book s) p with
    | none => (false, observe s)
    | some b => (true, observation (some (nextNonce (observe s) p)) b)
  cases h : action s p with
  | none =>
    rw [h, Option.map_none] at a
    simp only [perform, h, ← a]
  | some t =>
    rw [h, Option.map_some] at a
    simp only [perform, h, ← a, nonceOf _ _ _ h, viewOf (some t), Option.map_some]

structure Sample where
  before : View
  op : Posting
  accepted : Bool
  after : View

def agrees (r : Sample) : Bool :=
  decide (predict r.before r.op = (r.accepted, r.after))

theorem compared (r : Sample) (s : Store) (before : observe s = r.before)
    (ok : agrees r = true) : perform s r.op = (r.accepted, r.after) := by
  rw [compiledRule, before]
  exact of_decide_eq_true ok

#print axioms viewOf
#print axioms priorNonce
#print axioms nonceOf
#print axioms compiledRule
#print axioms compared

end Ghost.TotalWords
