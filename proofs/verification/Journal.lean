import MarkerStep

/- Observable state touched by the ordinary paths. Store words, balance
   words, nonces and account creation have separate keys. We project an
   account created at an absent address by its presence bit. The component
   writes that follow use their own journal entries. Logs are newest first
   per transaction and carry their global index. -/
namespace Ghost.Journal
open Spend

inductive Key where
  | storage (slot : Slot)
  | balance (a : Address)
  | nonce (a : Address)
  | present (a : Address)
  deriving DecidableEq

structure State (α : Type) where
  get : Key → Word
  logs : Word → List (Nat × α)
  count : Nat

inductive Edit (α : Type) where
  | put (key : Key) (value : Word)
  | emit (tx : Word) (payload : α)

inductive Undo where
  | restore (key : Key) (value : Word)
  | pop (tx : Word)

structure Frame (α : Type) where
  view : State α
  journal : List Undo

variable {α : Type}

def State.write (s : State α) (key : Key) (v : Word) : State α :=
  { s with get := fun k => if k = key then v else s.get k }

def State.emit (s : State α) (tx : Word) (log : α) : State α :=
  { s with logs := fun t => if t = tx then (s.count, log) :: s.logs t else s.logs t
           count := s.count + 1 }

def Undo.apply (s : State α) : Undo → State α
  | .restore k v => s.write k v
  | .pop tx =>
    { s with logs := fun t => if t = tx then (s.logs t).drop 1 else s.logs t
             count := s.count - 1 }

def Frame.save (f : Frame α) : Nat := f.journal.length

def Frame.push (f : Frame α) : Edit α → Frame α
  | .put k v =>
    ⟨f.view.write k v, .restore k (f.view.get k) :: f.journal⟩
  | .emit tx data => ⟨f.view.emit tx data, .pop tx :: f.journal⟩

-- 'push' takes the performed writes only. Equal storage writes and
-- touch-only bookkeeping have no observable change or undo record here.
def Frame.apply (f : Frame α) (xs : List (Edit α)) := xs.foldl Frame.push f

def Frame.pop (f : Frame α) : Frame α :=
  match f.journal with
  | [] => f
  | e :: xs => ⟨e.apply f.view, xs⟩

def Frame.unwind (f : Frame α) : Nat → Frame α
  | 0 => f
  | n + 1 => f.pop.unwind n

def Frame.revert (f : Frame α) (n : Nat) := f.unwind (f.save - n)

theorem restore (s : State α) (k : Key) (x : Word) :
    (s.write k x).write k (s.get k) = s := by
  have h : (fun q => if q = k then s.get k else if q = k then x else s.get q) = s.get := by
    funext q
    by_cases e : q = k <;> simp [e]
  unfold State.write
  simp only [h]

theorem removeLog (s : State α) (tx : Word) (a : α) :
    Undo.apply (s.emit tx a) (.pop tx) = s := by
  cases s with
  | mk get logs count =>
    simp only [Undo.apply,State.emit,Nat.add_sub_cancel,State.mk.injEq,true_and,and_true]
    funext t
    by_cases e : t = tx <;> simp [e]

theorem popPush (f : Frame α) (e : Edit α) : (f.push e).pop = f := by
  cases e
  · simp [Frame.push,Frame.pop,Undo.apply,restore]
  · simp [Frame.push,Frame.pop,removeLog]

theorem pushed (f : Frame α) (e : Edit α) :
    (f.push e).save = f.save+1 := by cases e <;> rfl

theorem rewinds (xs : List (Edit α)) (f : Frame α) (n : Nat) (old : n ≤ f.save) :
    (f.apply xs).revert n = f.revert n := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    change ((f.push x).apply xs).revert n = _
    rw [ih _ (by rw [pushed]; omega)]
    unfold Frame.revert
    rw [pushed, show f.save + 1 - n = f.save - n + 1 by omega, Frame.unwind, popPush]

theorem rollback (xs : List (Edit α)) (f : Frame α) :
    (f.apply xs).revert f.save = f := by
  rw [rewinds xs f f.save (Nat.le_refl _)]
  simp [Frame.revert,Frame.unwind]

theorem applyAppend (f : Frame α) (xs ys : List (Edit α)) :
    f.apply (xs++ys) = (f.apply xs).apply ys := List.foldl_append

theorem saveAppend (f : Frame α) (xs : List (Edit α)) :
    (f.apply xs).save = f.save + xs.length := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    change ((f.push a).apply xs).save = _
    rw [ih,pushed,List.length_cons]
    omega

theorem nested (f : Frame α) (first inner retry : List (Edit α)) :
    let checkpoint := f.apply first
    let after := (checkpoint.apply inner).revert checkpoint.save
    after = checkpoint ∧ (after.apply retry).revert f.save = f := by
  dsimp only
  rw [rollback, ←applyAppend,rollback]
  exact ⟨rfl,rfl⟩

theorem retrySame (f : Frame α) (history retry : List (Edit α)) :
    ((f.apply history).revert f.save).apply retry = f.apply retry := by rw [rollback]

-- The order of undo operations matters even for two consecutive writes
-- to one key. Use this as an executable regression when checking the
-- application of the source journal's descending traversal.
def blank : Frame Nat := ⟨⟨fun _ => 0, fun _ => [], 0⟩, []⟩

theorem repeated :
    let k := Key.storage (coinAccount, 5)
    let f := blank.apply [.put k 1, .put k 2, .emit 7 22, .emit 7 23, .emit 9 24]
    f.view.get k = 2 ∧ f.view.logs 7 = [(1,23),(0,22)] ∧
    (f.revert 0).view.get k = 0 ∧ (f.revert 0).view.logs 7 = [] ∧
    (f.revert 0).view.logs 9 = [] ∧ (f.revert 0).view.count = 0 := by decide +kernel

end Ghost.Journal
#print axioms Ghost.Journal.restore
#print axioms Ghost.Journal.removeLog
#print axioms Ghost.Journal.popPush
#print axioms Ghost.Journal.pushed
#print axioms Ghost.Journal.rewinds
#print axioms Ghost.Journal.rollback
#print axioms Ghost.Journal.applyAppend
#print axioms Ghost.Journal.saveAppend
#print axioms Ghost.Journal.nested
#print axioms Ghost.Journal.retrySame
#print axioms Ghost.Journal.repeated
