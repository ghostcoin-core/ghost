import QuotaPolicy

namespace Ghost.Quota

def anchor (head : Nat) := head - head % interval

theorem boundedAnchor (head : Nat) :
    anchor head ≤ head ∧ head - anchor head ≤ 19 ∧
    anchor head % interval = 0 ∧ anchor head / interval = head / interval := by
  unfold anchor interval
  omega

theorem currentAnchor (h multiple : Nat) (eligible : multiple ≤ h)
    (exactHeight : multiple % interval = 0) : multiple ≤ anchor h := by
  unfold anchor interval
  unfold interval at exactHeight
  omega

def workers (cores : Nat) := min 8 (max 1 (cores / 2))

theorem workerRange (cores : Nat) :
    1 ≤ workers cores ∧ workers cores ≤ 8 ∧ (2 ≤ cores → 2*workers cores ≤ cores) := by
  unfold workers
  omega

-- Abstract each exclusive section as entry, work and exit. Waiting for
-- the update lock has no entry event until after the previous holder leaves.
inductive Job where
  | query
  | update
  deriving DecidableEq

inductive Action where
  | enter (job : Job)
  | leave (job : Job)

def gate (held : List Job) : Action → List Job
  | .enter j => if held.isEmpty then [j] else held
  | .leave j => if held == [j] then [] else held

theorem exclusive (held : List Job) (single : held.length ≤ 1) (events : List Action) :
    (events.foldl gate held).length ≤ 1 := by
  induction events generalizing held with
  | nil => exact single
  | cons e tail ih =>
    rw [List.foldl_cons]
    apply ih
    cases e <;> simp only [gate] <;> split <;> simp_all

theorem busy (j k : Job) : gate [j] (.enter k) = [j] := by rfl

theorem freeAfter (j : Job) : gate [j] (.leave j) = [] := by simp [gate]

structure Published where
  current : Option Nat
  waiting : Option Nat
  deriving DecidableEq

inductive Result where
  | built (head : Nat)
  | unavailable
  | otherFailure
  deriving DecidableEq

def paused (s : Published) (a : Option Nat) : Bool :=
  a.isSome && a == s.waiting

-- A missing or zero anchor is represented by none. The header identifier
-- is distinct from its height. No equality of two heights is used as a fork test.
def publish (s : Published) (a : Option Nat) (r : Result) : Published :=
  if paused s a then ⟨none,s.waiting⟩
  else match r with
    | .built h => ⟨some h,none⟩
    | .unavailable => ⟨none,a⟩
    | .otherFailure => ⟨none,none⟩

theorem publishIff (s : Published) (a : Option Nat) (r : Result) (head : Nat) :
    (publish s a r).current = some head ↔ paused s a = false ∧ r = .built head := by
  cases r <;> cases test : paused s a <;> simp [publish,test]

theorem discarded (s : Published) (a : Option Nat) :
    (publish s a .unavailable).current = none ∧
    (publish s a .otherFailure).current = none := by
  cases test : paused s a <;> simp [publish,test]

theorem waits (s : Published) (a : Nat) (r : Result) :
    publish (publish s (some a) .unavailable) (some a) r = ⟨none,some a⟩ := by
  by_cases eq : s.waiting = some a
  · simp [publish,paused,eq]
  · have ne : some a ≠ s.waiting := Ne.symm eq
    simp [publish,paused,ne]

theorem replacement (s : Published) (a b head : Nat) (changed : a ≠ b) :
    publish (publish s (some a) .unavailable) (some b) (.built head) =
      ⟨some head,none⟩ := by
  have ne : b ≠ a := Ne.symm changed
  by_cases eq : s.waiting = some a
  · simp [publish,paused,eq,ne]
  · have miss : some a ≠ s.waiting := Ne.symm eq
    simp [publish,paused,miss,ne]

theorem disabledDuringWait (s : Published) (a h : Nat)
    (wait : s.waiting = some a) :
    (publish s (some a) (.built h)).current = none := by simp [publish,paused,wait]

theorem activeLatest (events : List (Option Nat × Result)) (init : Published)
    (a : Option Nat) (r : Result) (h : Nat) :
    let step := fun (s : Published) (e : Option Nat × Result) => publish s e.1 e.2
    ((events ++ [(a,r)]).foldl step init).current = some h →
      r = .built h ∧ paused (events.foldl step init) a = false := by
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,publishIff]
  exact fun z => z.symm

end Ghost.Quota

#print axioms Ghost.Quota.boundedAnchor
#print axioms Ghost.Quota.currentAnchor
#print axioms Ghost.Quota.workerRange
#print axioms Ghost.Quota.exclusive
#print axioms Ghost.Quota.busy
#print axioms Ghost.Quota.freeAfter
#print axioms Ghost.Quota.publishIff
#print axioms Ghost.Quota.discarded
#print axioms Ghost.Quota.waits
#print axioms Ghost.Quota.replacement
#print axioms Ghost.Quota.disabledDuringWait
#print axioms Ghost.Quota.activeLatest
