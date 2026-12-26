import StatefulProgress

namespace Ghost.VMStateful

open Ghost.VMFlow
open Ghost.Rollback (Reference View Edit applyEdit change record accountEdit put)
open Ghost.VMCalls (Work copyRun save)

def owned (a : Nat) : Work → Bool
  | .skip => true
  | .pair x y => owned a x && owned a y
  | .scope _ body => owned a body
  | .edit (.storage b ..) | .edit (.slot b _) | .edit (.transient b ..) => decide (a = b)
  | .edit (.refund _) | .edit (.log ..) | .edit (.address _) => true
  | _ => false

-- The sibling may use the same numeric slot. Only addresses, transaction
-- logs and the refund counter are shared across these two accounts.
structure Other (b : Nat) (before after : View) : Prop where
  account : after.objects b = before.objects b
  slots : ∀ key, after.slots (b,key) = before.slots (b,key)
  temp : ∀ key, after.transient (b,key) = before.transient (b,key)

theorem untouched (b : Nat) (v : View) : Other b v v :=
  ⟨rfl,fun _ => rfl,fun _ => rfl⟩

theorem Other.trans {b : Nat} {u v w : View} (one : Other b u v) (two : Other b v w) : Other b u w :=
  ⟨two.account.trans one.account,fun k => (two.slots k).trans (one.slots k),
    fun k => (two.temp k).trans (one.temp k)⟩

variable {a b : Nat} {w : Work} {x : Edit}

theorem otherEdit (r : Reference) (distinct : a ≠ b) (ok : owned a (.edit x)) :
    Other b (view r) (view (copyRun r (.edit x))) := by
  cases x with
  | storage owner key value =>
    simp only [owned,decide_eq_true_eq] at ok
    subst owner
    by_cases same : ((r.current.ledger.view.objects a).getD {}).storage key = value
    · simp only [copyRun,view,applyEdit,change,if_pos same]
      exact untouched _ _
    · simp only [copyRun,view,applyEdit,change,if_neg same,accountEdit]
      cases old : r.current.ledger.view.objects a <;>
        constructor <;> simp [record,View.set,put,Ne.symm distinct]
  | slot owner key =>
    simp only [owned,decide_eq_true_eq] at ok
    subst owner
    by_cases prior : r.current.ledger.view.slots (a,key) <;>
      constructor <;> simp [copyRun,view,applyEdit,change,prior,record,put,Ne.symm distinct]
  | transient owner key value =>
    simp only [owned,decide_eq_true_eq] at ok
    subst owner
    by_cases prior : r.current.ledger.view.transient (a,key) = value <;>
      constructor <;> simp [copyRun,view,applyEdit,change,prior,record,put,Ne.symm distinct]
  | address owner =>
    by_cases prior : r.current.ledger.view.warm owner <;>
      constructor <;> simp [copyRun,view,applyEdit,change,prior,record]
  | refund | log => exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  | _ => contradiction

theorem otherWork (r : Reference) (distinct : a ≠ b) (ok : owned a w) :
    Other b (view r) (view (copyRun r w)) := by
  induction w generalizing r with
  | skip => exact untouched _ _
  | edit x => exact otherEdit r distinct ok
  | pair x y left right =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
    exact (left r one).trans (right _ two)
  | scope failed body ih =>
    cases failed with
    | true => exact untouched _ _
    | false => exact ih (save r) ok

theorem counterScoped (a n v : Nat) : owned a (VMCalls.counterEdit n v) := by
  unfold VMCalls.counterEdit
  split <;> rfl

theorem storeScoped (a key gas n value : Nat) (ro warm : Bool) (slot : VMCalls.Cell) :
    owned a (VMCalls.storeWork gas ro slot value n a key warm) := by
  unfold VMCalls.storeWork
  split
  · rfl
  split <;> simp [owned,VMCalls.tentative,VMCalls.chargeEdits,counterScoped]

theorem handlersScoped (p : Program) (a : Nat) (s : Machine) (i : Instruction) :
    owned a (edits p a s i) := by
  cases i with
  | store => exact storeScoped _ _ _ _ _ _ _ _
  | load => simp [edits,owned]
  | plain op fee =>
    cases op <;> try rfl
    simp only [edits]
    split <;> simp [owned]
  | release | inspect =>
    simp only [edits]
    split <;> rfl
  | sized op =>
    simp only [edits]
    split <;> split <;> rfl
  | invoke k =>
    simp only [edits,invokeEdits]
    split
    · simp only [VMCalls.effects]
      split
      · split <;> rfl
      · rfl
    split <;> rfl
  | _ => rfl

theorem ownedStep (p : Program) (a : Nat) (s : Machine) : owned a (actions p a s) := by
  simp only [actions]
  split
  · exact handlersScoped p a s _
  · rfl

end Ghost.VMStateful

#print axioms Ghost.VMStateful.untouched
#print axioms Ghost.VMStateful.Other.trans
#print axioms Ghost.VMStateful.otherEdit
#print axioms Ghost.VMStateful.otherWork
#print axioms Ghost.VMStateful.counterScoped
#print axioms Ghost.VMStateful.storeScoped
#print axioms Ghost.VMStateful.handlersScoped
#print axioms Ghost.VMStateful.ownedStep
