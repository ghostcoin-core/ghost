import ExecutionStep
import Journal

/- Failure returns are read from the pinned source. Each phase represents
   its actual visible writes on success. The fallible planning routines
   must perform no visible write on failure. Calls with no error result
   must complete normally. -/
namespace Ghost.Journal
open Spend

variable {α : Type}

structure Effects (α : Type) where
  writes : Phase → List (Edit α)
  failed : Phase → Bool

def stops (e : Effects α) (op : Phase × Recovery) :=
  op.2 != .infallible && e.failed op.1

def run (e : Effects α) (snap : Nat) (f : Frame α) : Program → Frame α × Bool
  | [] => (f, true)
  | op :: rest =>
    if stops e op then
      (if op.2 = .restore then f.revert snap else f, false)
    else run e snap (f.apply (e.writes op.1)) rest

def published (p : Program) (e : Effects α) := p.flatMap (fun op => e.writes op.1)

def complete (p : Program) (e : Effects α) := !(p.any (stops e))

def protectedTail (p : Program) : Bool := p.all (fun op => op.2 != .direct)

def guarded : Program → Bool
  | [] => true
  | _ :: tail => protectedTail tail

def executed (p : Program) (e : Effects α) (f : Frame α) :=
  run e f.save f p

theorem exitsGuarded :
    guarded coinDeposit ∧ guarded dataDeposit ∧ guarded coinSpend ∧ guarded dataSpend := by
  decide +kernel

theorem markBeforeDebit :
    coinSpend.map Prod.fst = [.appendLeaf,.location,.position,.mark,.debitTotal,.payRecipient,.tipMiner,.receipt] ∧
    dataSpend.map Prod.fst = [.mark,.debitTotal,.tipMiner,.receipt] := by decide +kernel

theorem stopsRestore (e : Effects α) (op : Phase × Recovery)
    (safe : op.2 ≠ .direct) (stopped : stops e op) : op.2 = .restore := by
  rcases op with ⟨op,r⟩
  cases r <;> simp_all [stops]

theorem tailRun (p : Program) (e : Effects α) (f : Frame α) (snap : Nat)
    (ready : protectedTail p) (prior : snap ≤ f.save) :
    run e snap f p =
      if complete p e then (f.apply (published p e), true) else (f.revert snap, false) := by
  induction p generalizing f with
  | nil => rfl
  | cons op ps ih =>
    have both : op.2 ≠ .direct ∧ protectedTail ps := by simpa [protectedTail] using ready
    cases h : stops e op
    · have bound : snap ≤ (f.apply (e.writes op.1)).save := by rw [saveAppend]; omega
      simp only [run, h, Bool.false_eq_true, if_false, ih _ both.2 bound, rewinds _ f snap prior]
      simp [complete,published,h,applyAppend]
      rw [h, Bool.false_or]
    · simp [run, complete, h, stopsRestore e op both.1 h]

theorem allOrNone (p : Program) (e : Effects α) (f : Frame α)
    (safe : guarded p) :
    executed p e f =
      if complete p e then (f.apply (published p e), true) else (f, false) := by
  cases p with
  | nil => rfl
  | cons op ps =>
    cases h : stops e op
    · have bound : f.save ≤ (f.apply (e.writes op.1)).save := by rw [saveAppend]; omega
      simp only [executed, run, h, Bool.false_eq_true, if_false, tailRun _ _ _ _ safe bound,rollback]
      simp [complete,published,h,applyAppend]
      rw [h, Bool.false_or]
    · have undo : f.revert f.save = f := by simpa [Frame.apply] using rollback [] f
      simp [executed,run,h,complete,undo]

def Ordinary (p : Program) :=
  p = coinDeposit ∨ p = dataDeposit ∨ p = coinSpend ∨ p = dataSpend

theorem ordinaryGuard {p} (h : Ordinary p) : guarded p := by
  rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

theorem rejected {p} (h : Ordinary p) (e : Effects α) (f : Frame α)
    (fail : ¬complete p e) : executed p e f = (f,false) := by
  rw [allOrNone p e f (ordinaryGuard h),if_neg fail]

theorem accepted {p} (h : Ordinary p) (e : Effects α) (f : Frame α)
    (pass : complete p e) :
    executed p e f = (f.apply (published p e),true) := by
  rw [allOrNone p e f (ordinaryGuard h),if_pos pass]

-- Restore only while the caller's snapshot is still valid.
def resolve (p : Program) (e : Effects α) (f : Frame α) (keep : Bool) : Frame α × Bool :=
  let (g,ok) := executed p e f
  if keep then (g,ok) else (g.revert f.save,false)

theorem resolved {p} (h : Ordinary p) (e : Effects α) (f : Frame α) (keep : Bool) :
    resolve p e f keep =
      if keep && complete p e then (f.apply (published p e),true) else (f,false) := by
  unfold resolve
  rw [allOrNone _ _ _ (ordinaryGuard h)]
  cases keep <;> cases pass : complete p e <;> simp [Frame.revert,Frame.unwind] <;>
    exact rollback _ _

theorem discarded {p} (h : Ordinary p) (e : Effects α) (f : Frame α) :
    resolve p e f false = (f,false) := by rw [resolved h]; rfl

end Ghost.Journal
#print axioms Ghost.Journal.exitsGuarded
#print axioms Ghost.Journal.markBeforeDebit
#print axioms Ghost.Journal.stopsRestore
#print axioms Ghost.Journal.tailRun
#print axioms Ghost.Journal.allOrNone
#print axioms Ghost.Journal.ordinaryGuard
#print axioms Ghost.Journal.rejected
#print axioms Ghost.Journal.accepted
#print axioms Ghost.Journal.resolved
#print axioms Ghost.Journal.discarded
