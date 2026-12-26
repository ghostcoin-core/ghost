import RevisionLocal
import SharedSeed

namespace Ghost.VMRevisions

open Ghost.VMFlow (Program World addressLabel contract start)
open Ghost.VMStateful (Run Trial Request initialSlots deliver through transaction)
open Ghost.VMShared (base passiveAccount revisions Revisions)
open Ghost.Rollback (Entry Reference View Database project)
open Ghost.VMCalls (Work copyRun save warm)

-- Only the journal fields observable in the selected programs. An
-- unrecognized entry cannot match any row produced by the Go reader.
inductive Atom
  | balance (address previous : Nat)
  | nonce (address previous : Nat)
  | store (address key previous : Nat)
  | temp (address key previous : Nat)
  | slot (address key : Nat)
  | account (address : Nat)
  | refund (previous : Nat)
  | log (tx : Nat)
  | other
  deriving DecidableEq, Repr

def projectEntry : Entry → Atom
  | .balanceChange a x => .balance a x
  | .nonceChange a x => .nonce a x
  | .storageChange a k x => .store a k x
  | .transientStorageChange a k x => .temp a k x
  | .accessListAddSlotChange a k => .slot a k
  | .accessListAddAccountChange a => .account a
  | .refundChange x => .refund x
  | .addLogChange tx => .log tx
  | _ => .other

structure Point where
  ids : Revisions
  indices : List Nat
  entries : List Atom
  payer : Int
  caller : Int
  target : Int
  deriving DecidableEq, Repr

structure Series where
  initial : Point
  charged : Point
  entering : Point
  attempted : Point
  returned : Point
  finishing : Point
  final : Point
  deriving DecidableEq, Repr

def snapshot (d : Request) (db : Database) : Point :=
  let dirty := db.journal.ledger.dirties
  ⟨revisions db,db.validRevisions.map Rollback.Revision.journalIndex,
    db.journal.entries.map projectEntry,dirty d.p.context.sender,dirty d.a,dirty d.b⟩

def state (d : Request) (r : Reference) := snapshot d (project r)

def passive (t : Trial) : Program := {code := t.guest,initial := t.target.initial}
def untouched (t : Trial) : World := {warm := t.target.warm}

-- The two entries below the first snapshot are also checked. The
-- access-list preparation installs keys directly in the fresh list.
def initial (t : Trial) : View where
  objects b :=
    if b = addressLabel 21 then some {balance := 4000101}
    else if b = addressLabel 22 then some (contract t.program base (start t.program t.gas).world)
    else if b = 0x1031 then some (contract (passive t) passiveAccount (untouched t))
    else if b = addressLabel 23 then some {balance := 29}
    else none
  warm b := decide (b ∈ t.program.prepared)
  slots bk :=
    if bk.1 = addressLabel 22 then decide (bk.2 ∈ t.program.warm)
    else if bk.1 = 0x1031 then decide (bk.2 ∈ t.target.warm)
    else false
  logs tx := if tx = 0 then [(0,0)] else []
  logSize := 1

def original (t : Trial) : Reference := ⟨{ledger := {view := initial t}},[],0⟩

def prelude (t : Trial) : Work :=
  .pair (.edit (.balance (addressLabel 21) (4000101 - GasFees.prepay t.offer)))
    (.edit (.nonce (addressLabel 21) 1))

def seed (t : Trial) := copyRun (original t) (prelude t)

def charged (d : Request) (r : Reference) (tr : Run) :=
  warm (copyRun (save r) tr.first.body) d.site.args

def entered (d : Request) (r : Reference) (tr : Run) :=
  copyRun (save (charged d r tr)) (deliver d base passiveAccount)

def attempt (d : Request) (r : Reference) (tr : Run) :=
  copyRun (entered d r tr) tr.middle.body

def back (d : Request) (r : Reference) (tr : Run) :=
  copyRun (save r) (through d base passiveAccount tr)

def ending (d : Request) (r : Reference) (tr : Run) :=
  copyRun (back d r tr) tr.last.body

def completed (d : Request) (r : Reference) (tr : Run) :=
  copyRun r (transaction d base passiveAccount tr.first tr.middle tr.last)

def series (d : Request) (r : Reference) (tr : Run) : Series :=
  ⟨state d (save r),state d (charged d r tr),state d (entered d r tr),
   state d (attempt d r tr),state d (back d r tr),state d (ending d r tr),
   state d (completed d r tr)⟩

def agrees (t : Trial) (sample : String × Series) :=
  t.name == sample.1 &&
    match VMStateful.replay t.program t.target t.gas t.cuts with
    | none => false
    | some tr => decide (series (t.request tr) (seed t) tr = sample.2)

def compare : List Trial → List (String × Series) → Bool
  | [],[] => true
  | t::ts,s::ss => agrees t s && compare ts ss
  | _,_ => false

theorem compared {ts : List Trial} {ss : List (String × Series)} (matched : compare ts ss) :
    ts.length = ss.length ∧ ∀ (i : Nat) (t : Trial), ts[i]? = some t → ∃ s, ss[i]? = some s ∧ agrees t s := by
  induction ts generalizing ss with
  | nil =>
    cases ss with
    | nil => simp
    | cons => contradiction
  | cons t ts ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp matched
      obtain ⟨size,matched⟩ := ih tail
      refine ⟨congrArg Nat.succ size,?_⟩
      intro i u seen
      cases i with
      | zero =>
        cases seen
        exact ⟨s,rfl,first⟩
      | succ i => exact matched i u seen

end Ghost.VMRevisions

#print axioms Ghost.VMRevisions.compared
