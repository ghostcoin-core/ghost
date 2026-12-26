import AccountFees

namespace Ghost.AccountJournal

-- Labels preserve equality of byte strings, initial account values and
-- storage maps throughout each trace, including across multiple resets.
structure Sample where
  accepted : Bool
  rows : List (Option Row × Int)
  count : Nat
  last : Option Entry
  refund : Nat
  positions : List (Nat × Nat)
  next : Nat
  deriving DecidableEq, Repr

structure Trial where
  watch : List Address
  initial : List (Address × Row)
  steps : List (Command × Sample)

def fromRows (seed : List (Address × Row)) : DB :=
  let initial : Values := {rows := fun a => seed.lookup a}
  {current := {journal := {now := {state := initial}}}}

def observe (watch : List Address) (accepted : Bool) (s : DB) : Sample :=
  let w := s.current
  let j := w.journal
  let rows := watch.map fun a => (j.values.rows a,nodeDirty w a)
  ⟨accepted,rows,j.entries.length,j.entries.getLast?,j.values.refund,
    s.live.map (fun r => (r.id,r.journalIndex)),s.nextId⟩

-- An invalid revision raises the recorded panic before mutation.
-- The test recovers it so later commands can check the unchanged state.
def compareSteps (watch : List Address) (s : DB) : List (Command × Sample) → Bool
  | [] => true
  | (cmd,want) :: tail =>
    let result := nodeStep s cmd
    let next := result.getD s
    decide (observe watch result.isSome next = want) && compareSteps watch next tail

def compareTrial (t : Trial) :=
  compareSteps t.watch (fromRows t.initial) t.steps

end Ghost.AccountJournal
