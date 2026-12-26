import CreateFrame

namespace Ghost.VMCreate

open Ghost.VMFlow (view)
open Ghost.Rollback (Reference View applyEdit change record put accountEdit)
open Ghost.VMCalls (Work copyRun save nestedScopes)

-- The outer frame receives no value in this profile. The sender's
-- prepayment and transaction nonce precede this snapshot.
structure Snapshot where
  balance : Nat
  nonce : Nat
  target : Option Account
  warm : Bool
  deriving DecidableEq, Repr

def initial (c : Context) (warm : Bool) : Snapshot := ⟨c.balance,c.nonce,c.initial,warm⟩
def touched (c : Context) : Snapshot := ⟨c.balance,c.nonce+1,c.initial,true⟩
def deployed (c : Context) (amount : Nat) (code : List UInt8) : Snapshot :=
  ⟨c.balance-amount,c.nonce+1,some ⟨c.prior.balance+amount,1,code⟩,true⟩

def changed (c : Context) (warm : Bool) (x : Attempt) : Snapshot :=
  if x.response.reason = .deployed then deployed c x.input.value x.response.data
  else if x.response.reason.touched then touched c else initial c warm

def readback (c : Context) (warm : Bool) (tr : Record) : Snapshot :=
  if tr.halt.why.success then
    match tr.attempts with
    | [] => initial c warm
    | x::_ => changed c warm x
  else initial c warm

abbrev Label := List UInt8 → Nat

def Account.project (label : Label) (a : Account) : Rollback.Account :=
  {balance:=a.balance,nonce:=a.nonce,code:=label a.code}

structure Matches (maker : Nat) (base : Rollback.Account) (label : Label) (c : Context)
    (v : View) (expected : Snapshot) : Prop where
  creator : v.objects maker = some {base with balance:=expected.balance,nonce:=expected.nonce}
  target : v.objects c.address = expected.target.map (Account.project label)
  warm : v.warm c.address = expected.warm

def startAttempt (maker : Nat) (c : Context) : Work :=
  .pair (.edit (.nonce maker (c.nonce+1))) (.edit (.address c.address))

def setup (maker : Nat) (c : Context) (amount : Nat) : Work :=
  .pair (.edit (.create c.address))
    (.pair (.edit (.nonce c.address 1))
      (.pair (.edit (.balance maker (c.balance-amount)))
        (.edit (.balance c.address (c.prior.balance+amount)))))

def install (maker : Nat) (label : Label) (c : Context) (amount : Nat) (code : List UInt8) : Work :=
  .pair (setup maker c amount) (.edit (.code c.address (label code)))

def edits (maker : Nat) (label : Label) (c : Context) (x : Attempt) : Work :=
  if x.response.reason.touched then
    .pair (startAttempt maker c)
      (if x.response.reason.entered then
        if x.response.reason = .deployed then
          .scope false (install maker label c x.input.value x.response.data)
        else .scope true (setup maker c x.input.value)
      else .skip)
  else .skip

def body (maker : Nat) (label : Label) (c : Context) (tr : Record) : Work :=
  match tr.attempts with
  | [] => .skip
  | x::_ => edits maker label c x

def outer (maker : Nat) (label : Label) (c : Context) (tr : Record) : Work :=
  .scope (!tr.halt.why.success) (body maker label c tr)

variable {maker : Nat} {label : Label} {c : Context} {warm : Bool} {r : Reference}
  {base : Rollback.Account} {tr : Record}

theorem started (distinct : maker ≠ c.address)
    (sync : Matches maker base label c (view r) (initial c warm)) :
    Matches maker base label c (view (copyRun r (startAttempt maker c))) (touched c) := by
  obtain ⟨creator,target,access⟩ := sync
  unfold view at creator target access
  cases warm <;> simp [initial] at creator target access <;>
    constructor <;> simp [startAttempt,view,copyRun,applyEdit,change,accountEdit,creator,target,access,
      record,View.set,put,Ne.symm distinct,touched]

theorem installed (distinct : maker ≠ c.address)
    (sync : Matches maker base label c (view r) (touched c)) (amount : Nat) (code : List UInt8) :
    Matches maker base label c (view (copyRun r (install maker label c amount code)))
      (deployed c amount code) := by
  obtain ⟨creator,target,access⟩ := sync
  unfold view at creator target access
  simp only [touched] at creator target access
  cases prev : c.initial <;> rw [prev] at target <;>
    constructor <;> simp [install,setup,view,copyRun,applyEdit,change,accountEdit,creator,target,access,
      record,View.set,put,distinct,Ne.symm distinct,Account.project,deployed]

theorem attempted (distinct : maker ≠ c.address)
    (sync : Matches maker base label c (view r) (initial c warm)) (x : Attempt) :
    Matches maker base label c (view (copyRun r (edits maker label c x))) (changed c warm x) := by
  have started := started distinct sync
  have done := installed (r:=save (copyRun r (startAttempt maker c))) distinct
    (base:=base) (label:=label) started x.input.value x.response.data
  cases exit : x.response.reason <;>
    simp only [edits,changed,exit,Exit.touched,Exit.entered,↓reduceIte,Bool.false_eq_true,
      reduceCtorEq,copyRun]
  all_goals first | exact done | exact started | exact sync

theorem restored (ok : Rollback.Valid r) (maker : Nat) (label : Label) (c : Context)
    (failed : tr.halt.why.success = false) :
    ∃ after, VMCalls.execute (Rollback.project r) (outer maker label c tr) = some after ∧
      after.journal = r.current ∧ after.validRevisions = (Rollback.project r).validRevisions ∧
      r.next < after.nextRevisionId := by
  simp only [outer,failed,Bool.not_false]
  exact VMCalls.restoreParent r ok _

theorem journal (ok : Rollback.Valid r) (distinct : maker ≠ c.address)
    (sync : Matches maker base label c (view r) (initial c warm)) (tr : Record) :
    ∃ after, VMCalls.execute (Rollback.project r) (outer maker label c tr) = some after ∧
      Matches maker base label c after.journal.ledger.view (readback c warm tr) ∧
      (tr.halt.why.success = false → after.journal = r.current ∧
        after.validRevisions = (Rollback.project r).validRevisions) := by
  have exactRun := (nestedScopes r ok (outer maker label c tr)).run
  refine ⟨_,exactRun,?_,?_⟩
  · change Matches _ _ _ _ (view (copyRun r _)) _
    cases status : tr.halt.why.success with
    | false => simpa only [readback,status,Bool.false_eq_true,↓reduceIte,outer,copyRun,Bool.not_false]
        using sync
    | true =>
      cases attempts : tr.attempts with
      | nil => simpa only [readback,status,attempts,↓reduceIte,outer,copyRun,body,Bool.not_true,Bool.false_eq_true]
          using sync
      | cons x rest =>
        have moved := attempted (r:=save r) distinct (base:=base) (label:=label) (warm:=warm) sync x
        simpa only [readback,status,attempts,↓reduceIte,outer,copyRun,body,Bool.not_true,Bool.false_eq_true]
          using moved
  · intro failed
    simp only [outer,failed,copyRun,Bool.not_false,↓reduceIte]
    exact ⟨rfl,rfl⟩

theorem failedConstructor (x : Attempt) (parent : tr.halt.why.success)
    (single : tr.attempts = [x]) (reached : x.response.reason.touched)
    (failed : x.response.reason ≠ .deployed) (c : Context) (warm : Bool) :
    readback c warm tr = ⟨c.balance,c.nonce+1,c.initial,true⟩ := by
  simp [readback,parent,single,changed,reached,failed,touched]

theorem retained (x : Attempt) (parent : tr.halt.why.success)
    (single : tr.attempts = [x]) (success : x.response.reason = .deployed)
    (c : Context) (warm : Bool) :
    readback c warm tr =
      ⟨c.balance-x.input.value,c.nonce+1,
        some ⟨c.prior.balance+x.input.value,1,x.response.data⟩,true⟩ := by
  simp [readback,parent,single,changed,success,deployed]

theorem conserved {p : VMFlow.Program} {budget : Nat} {s : VMFlow.Machine}
    (out : Result p c budget s tr) (warm : Bool) :
    let actual := readback c warm tr
    actual.balance + (actual.target.getD {}).balance = c.balance + c.prior.balance := by
  unfold readback
  split
  · cases seen : tr.attempts with
    | nil => rfl
    | cons x rest =>
      have reply := (out.linked x (by simp [seen])).1
      simp only [changed]
      split
      next yes =>
        have enough := (successEntered reply yes).1
        simp only [deployed,Option.getD_some]
        omega
      split <;> rfl
  · rfl

end Ghost.VMCreate

#print axioms Ghost.VMCreate.started
#print axioms Ghost.VMCreate.installed
#print axioms Ghost.VMCreate.attempted
#print axioms Ghost.VMCreate.restored
#print axioms Ghost.VMCreate.journal
#print axioms Ghost.VMCreate.failedConstructor
#print axioms Ghost.VMCreate.retained
#print axioms Ghost.VMCreate.conserved
