import CoinStatus

namespace Ghost.CoinRecovery

abbrev capacity : Nat := 4294967296
abbrev noPosition : Nat := 1099511627775

inductive Problem where
  | chain | header | receipts | sequence | leaf | zero | duplicate | full
  | coinRoot | markerRoot | conflict | context
  deriving DecidableEq

structure Progress where
  count : Nat := 0
  lastHeight : Nat := 0
  width : Nat := 0
  full : Option Anchor := none
  earlier : List Anchor := []
  log : Ledger := []
  deriving DecidableEq

def global (r : Record) := r.tree * capacity + r.position
def rollover (r : Record) := r.position == 0 && r.tree != 0

-- On the reachable domain count is the expected next global position.
-- The reserved position is reached long before the u32 tree index wraps.
def inOrder (s : Progress) (h : Nat) (r : Record) : Bool :=
  decide (r.tree < capacity ∧ r.position < capacity) &&
    global r == s.count && (r.position != 0 || h != s.lastHeight)

def fits (s : Progress) (r : Record) : Bool :=
  decide (global r < noPosition) && r.leaf != 0 &&
    (if rollover r then s.full.isSome
     else decide (s.width < capacity) && s.width == r.position)

def markerCheck (s : Progress) (key : Nat) : Option Problem :=
  if key = 0 then some .zero
  else if noPosition < s.log.length + 1 then some .full
  else if spent s.log key then some .duplicate else none

def recordCheck (s : Progress) (h : Nat) (r : Record) : Option Problem :=
  if !inOrder s h r then some .sequence
  else if !fits s r then some .leaf
  else r.event.spent.bind (markerCheck s)

def addition (r : Record) : Ledger :=
  match r.event.spent with
  | none => []
  | some k => [(k,global r)]

def advance (s : Progress) (h : Nat) (r : Record) : Progress :=
  { count := s.count + 1, lastHeight := h,
    width := if rollover r then 1 else s.width + 1,
    full := if rollover r then none else s.full,
    earlier := if rollover r then s.earlier ++ s.full.toList else s.earlier,
    log := s.log ++ addition r }

theorem validRecord (s : Progress) (h : Nat) (r : Record) :
    recordCheck s h r = none ↔ inOrder s h r = true ∧ fits s r = true ∧
      ∀ k, r.event.spent = some k →
        k ≠ 0 ∧ s.log.length + 1 ≤ noPosition ∧ spent s.log k = false := by
  cases a : inOrder s h r <;> cases b : fits s r <;> cases c : r.event.spent <;>
    simp [recordCheck,a,b,c,markerCheck]
  split <;> simp_all
  split
  · simp_all; omega
  · split <;> simp_all <;> omega

theorem exactPosition {s : Progress} {h : Nat} {r : Record} (ok : recordCheck s h r = none) :
    global r = s.count ∧ global r < noPosition ∧ r.tree ≤ 255 ∧ r.position < capacity ∧
      (r.position = 0 → h ≠ s.lastHeight) := by
  obtain ⟨seq,fit,_⟩ := (validRecord ..).mp ok
  simp [inOrder] at seq
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at fit
  unfold global capacity noPosition at *
  omega

theorem uniquePosition {s : Progress} {h : Nat} {r q : Record}
    (a : recordCheck s h r = none) (b : recordCheck s h q = none) :
    r.tree = q.tree ∧ r.position = q.position := by
  have hr := exactPosition a
  have hq := exactPosition b
  unfold global capacity at *
  omega

theorem cannotRollSameBlock (s : Progress) (h : Nat) (last next : Record)
    (z : next.position = 0) :
    recordCheck (advance s h last) h next = some .sequence := by
  simp [recordCheck,inOrder,z,advance]

theorem rollFinal {s : Progress} {h : Nat} {r : Record} (ok : recordCheck s h r = none)
    (roll : rollover r = true) :
    ∃ a, s.full = some a ∧ (advance s h r).earlier = s.earlier ++ [a] ∧
      (advance s h r).width = 1 ∧ (advance s h r).full = none := by
  have fitsHere := ((validRecord ..).mp ok).2.1
  cases e : s.full <;> simp [fits,advance,roll,e] at fitsHere ⊢

theorem markerFresh {s : Progress} {h k : Nat} {r : Record}
    (ok : recordCheck s h r = none) (reveal : r.event = .reveal k) :
    spent s.log k = false ∧ spent (advance s h r).log k = true ∧
    (advance s h r).log = s.log ++ [(k,s.count)] := by
  have guard := ((validRecord ..).mp ok).2.2 k (by simp [reveal,Event.spent])
  simp [advance,addition,reveal,Event.spent,(exactPosition ok).1,
    spendThroughTip,guard.2.2,spendIff,guard.1]

def recordsCheck (h : Nat) (s : Progress) : List Record → Option Problem
  | [] => none
  | r :: rs => (recordCheck s h r).or (recordsCheck h (advance s h r) rs)

def applyRecords (h : Nat) (s : Progress) (rs : List Record) :=
  rs.foldl (fun p r => advance p h r) s

theorem recordsCons (h : Nat) (s : Progress) (r : Record) (rs : List Record) :
    recordsCheck h s (r :: rs) = none ↔
      recordCheck s h r = none ∧ recordsCheck h (advance s h r) rs = none := by
  cases e : recordCheck s h r <;> simp [recordsCheck,e]

theorem recordsExact (h : Nat) (s : Progress) (rs : List Record) :
    (applyRecords h s rs).count = s.count + rs.length ∧
    (applyRecords h s rs).log = s.log ++ rs.flatMap addition := by
  induction rs generalizing s with
  | nil => simp [applyRecords]
  | cons r rs ih =>
    change (applyRecords h (advance s h r) rs).count = _ ∧
      (applyRecords h (advance s h r) rs).log = _
    rw [(ih _).1,(ih _).2]
    simp [advance]
    omega

theorem distinctSpends (h : Nat) (s : Progress) (rs : List Record)
    (start : (s.log.map Prod.fst).Nodup) (ok : recordsCheck h s rs = none) :
    ((applyRecords h s rs).log.map Prod.fst).Nodup := by
  induction rs generalizing s with
  | nil => exact start
  | cons r rs ih =>
    obtain ⟨good,rest⟩ := (recordsCons ..).mp ok
    apply ih (advance s h r) _ rest
    cases event : r.event.spent with
    | none => simpa [advance,addition,event] using start
    | some key =>
      have guard := ((validRecord ..).mp good).2.2 key event
      simp only [advance,addition,event,List.map_append,List.map_singleton,List.nodup_append]
      refine ⟨start,by simp,?_⟩
      intro a ha b hb eq
      obtain ⟨⟨j,p⟩,mem,rfl⟩ := List.mem_map.mp ha
      have same : j = key := eq.trans (List.mem_singleton.mp hb)
      subst j
      have hit := (spendIff ..).mpr ⟨guard.1,p,mem⟩
      exact Bool.noConfusion (guard.2.2.symm.trans hit)

end Ghost.CoinRecovery

#print axioms Ghost.CoinRecovery.validRecord
#print axioms Ghost.CoinRecovery.exactPosition
#print axioms Ghost.CoinRecovery.uniquePosition
#print axioms Ghost.CoinRecovery.cannotRollSameBlock
#print axioms Ghost.CoinRecovery.rollFinal
#print axioms Ghost.CoinRecovery.markerFresh
#print axioms Ghost.CoinRecovery.recordsCons
#print axioms Ghost.CoinRecovery.recordsExact
#print axioms Ghost.CoinRecovery.distinctSpends
