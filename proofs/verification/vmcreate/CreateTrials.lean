import CreateJournal

namespace Ghost.VMCreate

open Ghost.VMFlow

structure Observation where
  why : Reason
  left : Nat
  counter : Nat
  output : List UInt8
  status : Bool
  gas : Nat
  cumulative : Nat
  remaining : Nat
  pool : Nat
  payer : Nat
  beneficiary : Nat
  snapshot : Snapshot
  reason : Option Exit
  callback : Option Attempt
  deriving DecidableEq, Repr

structure Trial where
  name : String
  code : List UInt8
  creation : Context
  warm : Bool
  gas : Nat
  intrinsic : Nat
  events : List Event
  observed : Observation
  deriving Repr

def Trial.access (t : Trial) : List Intrinsic.Access :=
  if t.warm then [⟨t.creation.address,[]⟩] else []

def Trial.offer (t : Trial) : GasFees.Offer := ⟨t.intrinsic+t.gas,20,4,7,0⟩

def Trial.program (t : Trial) : Program :=
  let p : Program := {code:=t.code,context:={coinbase:=addressLabel 23}}
  publicFrame p t.offer (addressLabel 21) (addressLabel 22) t.creation.balance 817000 t.access

def summary (t : Trial) (tr : Record) : Observation :=
  let u := usage tr.halt
  let r := receipt t.offer 17000 tr.halt
  let pool := GasFees.returnGas t.offer u (GasFees.buy t.offer 4000101 800000).pool
  let payer := 4000101 - GasFees.prepay t.offer + GasFees.returnValue t.offer u
  let first := tr.attempts.head?
  ⟨tr.halt.why,u.left,u.counter,r.output,r.status,r.gas,r.cumulative,
    GasFees.remaining t.offer u,pool,payer,29 + GasFees.reward t.offer u,
    readback t.creation t.warm tr,first.map (·.response.reason),
    first.filter (·.response.reason.entered)⟩

def Trial.admitted (t : Trial) : Bool :=
  let entry := accountEntry t.program t.access 62744 t.offer 4000101 800000
  decide (Intrinsic.payload (Intrinsic.measure [] t.access) ≤ Intrinsic.accountLimit) &&
  decide (t.intrinsic = initialCost t.program t.access 62744) &&
  decide (entry.verdict = .ready) && decide (entry.purchase.left = t.gas) &&
  decide (GasFees.gate t.offer 4000101 800000 = .ok)

def Trial.accepts (t : Trial) : Bool :=
  t.admitted && parentCode t.program && decide (t.program.code.length + 32 < 2^63) &&
    decide (t.gas < 2^63) && decide (t.events.length ≤ t.gas + 1) &&
    decide (addressLabel 22 ≠ t.creation.address)

def check (t : Trial) :=
  t.accepts && match simulate t.program t.creation t.events.length (start t.program t.gas) with
    | none => false
    | some tr => decide (tr.attempts.length ≤ 1 ∧ tr.events = t.events ∧
        summary t tr = t.observed)

structure Checked (t : Trial) (tr : Record) : Prop where
  admitted : t.admitted
  allowed : parentCode t.program
  distinct : addressLabel 22 ≠ t.creation.address
  single : tr.attempts.length ≤ 1
  ran : simulate t.program t.creation (t.gas+1) (start t.program t.gas) = some tr
  observations : tr.events = t.events ∧ summary t tr = t.observed
  settled : Settled t.program t.creation t.offer t.gas t.intrinsic 17000 800000 4000101 817000 tr

theorem canonical {t : Trial} (checked : check t) : ∃ tr, Checked t tr := by
  simp only [check,Trial.accepts,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨entry,code⟩,wide⟩,small⟩,enough⟩,different⟩,test⟩ := checked
  cases short : simulate t.program t.creation t.events.length (start t.program t.gas) with
  | none => simp [short] at test
  | some tr =>
    simp only [short,decide_eq_true_eq] at test
    have conditions := entry
    simp only [Trial.admitted,Bool.and_eq_true,decide_eq_true_eq] at conditions
    exact ⟨tr,entry,code,different,test.1,extend short enough,test.2,
      settle wide small (GasFees.accepted.mp conditions.2) rfl rfl rfl (by decide) short⟩

theorem database {t : Trial} {tr : Record} (agrees : Checked t tr)
    {r : Rollback.Reference} (valid : Rollback.Valid r)
    {base : Rollback.Account} {label : Label}
    (sync : Matches (addressLabel 22) base label t.creation (view r) (initial t.creation t.warm)) :
    ∃ after, VMCalls.execute (Rollback.project r) (outer (addressLabel 22) label t.creation tr) = some after ∧
      Matches (addressLabel 22) base label t.creation after.journal.ledger.view t.observed.snapshot ∧
      (t.observed.status = false → after.journal = r.current ∧
        after.validRevisions = (Rollback.project r).validRevisions) := by
  rw [← agrees.observations.2]
  exact journal valid agrees.distinct sync tr

theorem constructor {t : Trial} {tr : Record} {x : Attempt} (agrees : Checked t tr)
    (callback : t.observed.callback = some x) :
    tr.attempts = [x] ∧ runInit x.input = some x.response ∧
      ∃ s, Valid t.program t.gas s ∧ Ready x.input.kind s ∧ x.input = request x.input.kind s ∧
        opcode t.program s = x.input.kind.byte ∧ fee x.input.kind s x.response ∈ tr.costs := by
  rw [← agrees.observations.2] at callback
  have size := agrees.single
  cases seen : tr.attempts with
  | nil => simp [summary,seen] at callback
  | cons z rest =>
    simp only [seen,List.length_cons] at size
    have empty : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst rest
    simp only [summary,seen,List.head?_cons,Option.filter] at callback
    split at callback
    next entered =>
      cases callback
      obtain ⟨contact,ready⟩ := agrees.settled.execution.linked x (by simp [seen])
      exact ⟨rfl,(hostRun contact).2.2.2 entered,ready⟩
    · contradiction

end Ghost.VMCreate

#print axioms Ghost.VMCreate.canonical
#print axioms Ghost.VMCreate.database
#print axioms Ghost.VMCreate.constructor
