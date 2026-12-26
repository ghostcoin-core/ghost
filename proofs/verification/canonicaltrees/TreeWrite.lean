import TreePrefix

namespace Ghost.CanonicalTrees

abbrev Coin := Nat × Nat -- tag, commitment label
abbrev Spend := Nat × Option Nat -- marker, appended global position

-- Logical rows omit the sentinel. Entry i has global position i,
-- index position i+1 and the paired commitment. The runtime frontier
-- represents the second projection. Digests remain observations.
structure Forest where
  coins : List Coin := []
  spends : List Spend := []
  deriving DecidableEq

structure Block where
  height : Nat
  hash : Nat
  start : Nat
  tags : List Nat
  leaves : List Nat
  markers : List Nat
  appended : List (Option Nat)
  digest : Option Nat

def pairs (b : Block) := b.tags.zip b.leaves
def payments (b : Block) := b.markers.zip b.appended

def expanded (s : Forest) (b : Block) : Forest :=
  ⟨s.coins ++ pairs b, s.spends ++ payments b⟩

def modifies (b : Block) := changed b.leaves.length b.appended.length

def grows (s t : Forest) := s.coins <+: t.coins ∧ s.spends <+: t.spends

theorem growsSelf (s : Forest) : grows s s :=
  ⟨⟨[],List.append_nil _⟩,⟨[],List.append_nil _⟩⟩

theorem growsTrans (h : grows s t) (k : grows t u) : grows s u :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

inductive Problem where
  | blockHash | roots | digest | counts | start
  | zero | position | full | duplicate
  | coinRoot | indexRoot | markerRoot
  deriving DecidableEq

def coinFault (n tag : Nat) : Option Problem :=
  if tag = 0 then some .zero else if n ≥ sentinelLimit then some .position
  else if n+1 > sentinelLimit then some .full else none

def spendFault (prior : List Spend) (p : Spend) : Option Problem :=
  if p.1 = 0 then some .zero
  else if p.2.any (· ≥ sentinelLimit) then some .position
  else if prior.length+1 > sentinelLimit then some .full
  else if p.1 ∈ prior.map Prod.fst then some .duplicate else none

-- For a reachable index, the native duplicate check on (tag,position)
-- cannot match a prior position. Reusing a tag by itself is permitted.
theorem nextUnused (rows : List Coin) {tag i : Nat} :
    (tag,rows.length) ∉ rows.zipIdx.map (fun (row,j) => (row.1,j)) ∧
    (coinFault i tag = none ↔ tag ≠ 0 ∧ i < sentinelLimit) := by
  constructor
  · simp; intro x mem; have bound := (List.mem_zipIdx mem).2.1; omega
  · simp [coinFault]; grind

theorem spendGate (prior : List Spend) (p : Spend) :
    spendFault prior p = none ↔ p.1 ≠ 0 ∧ (∀ i, p.2 = some i → i < sentinelLimit) ∧
      prior.length < sentinelLimit ∧ p.1 ∉ prior.map Prod.fst := by
  cases e : p.2 <;> simp [spendFault,e,-List.mem_map] <;> grind

structure Write where
  state : Forest
  error : Option Problem

def appendCoins (s : Forest) : List Coin → Write
  | [] => ⟨s,none⟩
  | c::cs =>
    match coinFault s.coins.length c.1 with
    | some e => ⟨s,some e⟩
    | none => appendCoins {s with coins := s.coins ++ [c]} cs

def appendSpends (s : Forest) : List Spend → Write
  | [] => ⟨s,none⟩
  | p::ps =>
    match spendFault s.spends p with
    | some e => ⟨s,some e⟩
    | none => appendSpends {s with spends := s.spends ++ [p]} ps

def sized (b : Block) : Bool :=
  b.tags.length == b.leaves.length && b.markers.length == b.appended.length

def applyBlock (s : Forest) (b : Block) : Write :=
  if !sized b then ⟨s,some .counts⟩
  else if b.start ≠ s.coins.length then ⟨s,some .start⟩
  else
    let coins := appendCoins s (pairs b)
    if coins.error.isSome then coins else appendSpends coins.state (payments b)

theorem partialCoins (s : Forest) (cs : List Coin) :
    grows s (appendCoins s cs).state ∧
    ((appendCoins s cs).error = none →
      (appendCoins s cs).state = {s with coins := s.coins ++ cs}) := by
  induction cs generalizing s with
  | nil => exact ⟨growsSelf _,by simp [appendCoins]⟩
  | cons c cs ih =>
    cases e : coinFault s.coins.length c.1 with
    | some err => simp only [appendCoins,e]; exact ⟨growsSelf _,by simp⟩
    | none =>
      have pair := ih {s with coins := s.coins ++ [c]}
      simp only [appendCoins,e]
      refine ⟨growsTrans (t := {s with coins := s.coins ++ [c]}) ⟨List.prefix_append ..,(growsSelf s).2⟩ pair.1,?_⟩
      intro ok; simpa using pair.2 ok

theorem partialSpends (s : Forest) (ps : List Spend) :
    grows s (appendSpends s ps).state ∧
    ((appendSpends s ps).error = none →
      (appendSpends s ps).state = {s with spends := s.spends ++ ps}) := by
  induction ps generalizing s with
  | nil => exact ⟨growsSelf _,by simp [appendSpends]⟩
  | cons p ps ih =>
    cases e : spendFault s.spends p with
    | some err => simp only [appendSpends,e]; exact ⟨growsSelf _,by simp⟩
    | none =>
      have pair := ih {s with spends := s.spends ++ [p]}
      simp only [appendSpends,e]
      refine ⟨growsTrans (t := {s with spends := s.spends ++ [p]}) ⟨(growsSelf s).1,List.prefix_append ..⟩ pair.1,?_⟩
      intro ok; simpa using pair.2 ok

theorem partialWrite (s : Forest) (b : Block) : grows s (applyBlock s b).state := by
  unfold applyBlock
  split
  · apply growsSelf
  split
  · apply growsSelf
  dsimp only
  split
  · exact (partialCoins s _).1
  exact growsTrans (partialCoins s _).1 (partialSpends _ _).1

theorem applySuccess (ok : (applyBlock s b).error = none) :
    b.start = s.coins.length ∧ sized b = true ∧ (applyBlock s b).state = expanded s b := by
  cases size : sized b with
  | false => simp [applyBlock,size] at ok
  | true =>
    by_cases start : b.start = s.coins.length
    · cases coin : (appendCoins s (pairs b)).error with
      | some err => simp [applyBlock,size,start,coin] at ok
      | none =>
        have first := (partialCoins s _).2 coin
        simp only [applyBlock,size,Bool.not_true,Bool.false_eq_true,if_false,start,ne_eq,
          not_true_eq_false,coin,Option.isSome_none] at ok ⊢
        rw [(partialSpends _ _).2 ok,first]
        exact ⟨trivial,trivial,rfl⟩
    simp [applyBlock,size,start] at ok

theorem idle (quiet : modifies b = false) : expanded s b = s := by
  simp [modifies,changed] at quiet
  simp [expanded,pairs,payments,quiet.1,quiet.2]

theorem coinCount (ok : (applyBlock s b).error = none) :
    (applyBlock s b).state.coins.length = s.coins.length + b.leaves.length ∧
    (applyBlock s b).state.spends.length = s.spends.length + b.appended.length := by
  obtain ⟨_,size,written⟩ := applySuccess ok
  simp [sized] at size
  simp [written,expanded,pairs,payments,size.1,size.2]

-- Apply the existing prefix inverse to both linked indexes. The lookup
-- key represents the pair (tag,global position), the marker key its value.
theorem restoreBoth {look spend : Ghost.CoinRecovery.LowIndex}
    {a b c d : Ghost.CoinRecovery.Leaves}
    (first : Ghost.CoinRecovery.Appends look a xs b)
    (second : Ghost.CoinRecovery.Appends spend c ys d) :
    Ghost.CoinRecovery.rewindTo look b a.length = a ∧
    Ghost.CoinRecovery.rewindTo spend d c.length = c :=
  ⟨Ghost.CoinRecovery.undoTrial first,Ghost.CoinRecovery.undoTrial second⟩

#print axioms growsSelf
#print axioms growsTrans
#print axioms nextUnused
#print axioms spendGate
#print axioms partialCoins
#print axioms partialSpends
#print axioms partialWrite
#print axioms applySuccess
#print axioms idle
#print axioms coinCount
#print axioms restoreBoth

end Ghost.CanonicalTrees
