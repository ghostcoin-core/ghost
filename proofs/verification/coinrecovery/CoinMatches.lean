import CoinNotes

namespace Ghost.CoinRecovery

structure Matches where
  coins : List Coin := []
  discarded : List Discard := []
  conflict : Bool := false
  deriving DecidableEq

def first (m : Matches) (marker : Nat) :=
  m.coins.find? (fun coin => coin.marker == marker)

def observe (m : Matches) : Decision → Matches
  | .skip => m
  | .discard d => { m with discarded := m.discarded ++ [d] }
  | .keep c =>
    match first m c.marker with
    | none => { m with coins := m.coins ++ [c] }
    | some old => { m with conflict := m.conflict || old.leaf != c.leaf }

def tracked (m : Matches) (settled : Nat) : Decision → Option Nat
  | .keep c =>
    if (first m c.marker).isNone && decide (c.height ≤ settled) && c.amount != 0
    then some m.coins.length else none
  | _ => none

theorem trackedIff (m : Matches) (s : Nat) (d : Decision) (i : Nat) :
    tracked m s d = some i ↔
    ∃ c, d = .keep c ∧ first m c.marker = none ∧
      c.height ≤ s ∧ c.amount ≠ 0 ∧ m.coins.length = i := by
  cases d <;> simp [tracked,and_assoc]

theorem freshIndex {m : Matches} {s i : Nat} {d : Decision}
    (ok : tracked m s d = some i) :
    ∃ c, d = .keep c ∧ (observe m d).coins[i]? = some c := by
  obtain ⟨c,rfl,free,_,_,rfl⟩ := (trackedIff _ _ _ _).mp ok
  exact ⟨c,rfl,by simp [observe,free]⟩

theorem repeatSame {m : Matches} {c a : Coin}
    (seen : first m c.marker = some a) (same : a.leaf = c.leaf) :
    observe m (.keep c) = m := by
  simp [observe,seen,same]

theorem repeatConflict {m : Matches} {c a : Coin}
    (seen : first m c.marker = some a) (diff : a.leaf ≠ c.leaf) :
    (observe m (.keep c)).conflict = true ∧
    (observe m (.keep c)).coins = m.coins := by
  simp [observe,seen,diff]

theorem firstRetained {m : Matches} {key : Nat} {c : Coin}
    (present : first m key = some c) (d : Decision) :
    first (observe m d) key = some c := by
  cases d with
  | skip | discard => exact present
  | keep a =>
    cases e : first m a.marker with
    | none =>
      unfold first at present
      simp only [observe,e]
      simp [first,List.find?_append,present]
    | some => simpa [observe,e] using present

theorem distinctStep (m : Matches) (d : Decision) (h : (m.coins.map Coin.marker).Nodup) :
    ((observe m d).coins.map Coin.marker).Nodup := by
  cases d with
  | skip | discard => exact h
  | keep c =>
    cases e : first m c.marker with
    | some => simpa [observe,e] using h
    | none =>
      simp only [observe,e,List.map_append,List.map_singleton,List.nodup_append]
      refine ⟨h,by simp,?_⟩
      intro k mem j one
      obtain ⟨a,inList,rfl⟩ := List.mem_map.mp mem
      have key := List.mem_singleton.mp one
      subst j
      exact fun bad => List.find?_eq_none.mp e a inList (by simpa using bad)

def collect (m : Matches) (ds : List Decision) := ds.foldl observe m

theorem distinctAll (m : Matches) (ds : List Decision)
    (h : (m.coins.map Coin.marker).Nodup) :
    ((collect m ds).coins.map Coin.marker).Nodup := by
  induction ds generalizing m with
  | nil => exact h
  | cons d ds ih => exact ih (observe m d) (distinctStep m d h)

theorem retainedAll {m : Matches} {key : Nat} {c : Coin}
    (seen : first m key = some c) (ds : List Decision) :
    first (collect m ds) key = some c := by
  induction ds generalizing m with
  | nil => exact seen
  | cons d ds ih => exact ih (firstRetained seen d)

theorem conflictAll (m : Matches) (ds : List Decision) (set : m.conflict = true) :
    (collect m ds).conflict = true := by
  induction ds generalizing m with
  | nil => exact set
  | cons d ds ih =>
    apply ih (observe m d)
    cases d with
    | skip | discard => exact set
    | keep c => cases e : first m c.marker <;> simp [observe,e,set]

def discardedOnly : Decision → Option Discard
  | .discard d => some d
  | _ => none

theorem discardOrder (m : Matches) (ds : List Decision) :
    (collect m ds).discarded = m.discarded ++ ds.filterMap discardedOnly := by
  induction ds generalizing m with
  | nil => simp [collect]
  | cons d ds ih =>
    change (collect (observe m d) ds).discarded = _
    rw [ih]
    cases d with
    | skip | discard => simp [observe,discardedOnly]
    | keep c => cases e : first m c.marker <;> simp [observe,e,discardedOnly]

end Ghost.CoinRecovery

#print axioms Ghost.CoinRecovery.trackedIff
#print axioms Ghost.CoinRecovery.freshIndex
#print axioms Ghost.CoinRecovery.repeatSame
#print axioms Ghost.CoinRecovery.repeatConflict
#print axioms Ghost.CoinRecovery.firstRetained
#print axioms Ghost.CoinRecovery.distinctStep
#print axioms Ghost.CoinRecovery.distinctAll
#print axioms Ghost.CoinRecovery.retainedAll
#print axioms Ghost.CoinRecovery.conflictAll
#print axioms Ghost.CoinRecovery.discardOrder
