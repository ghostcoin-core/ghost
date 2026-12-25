import MinerLayout

namespace Ghost.Miner

/-- Downloaded block content item in `eth/downloader/downloader.go`. -/
structure FetchItem (Hash : Type) where
  height : Nat
  hash : Hash
  deriving DecidableEq, Repr

/-- Partition produced by `splitAroundPivot`. -/
structure SplitResult (Hash : Type) where
  pivot : Option (FetchItem Hash)
  before : List (FetchItem Hash)
  after : List (FetchItem Hash)
  deriving DecidableEq, Repr

/-- Non-decreasing block heights across a downloaded batch. -/
def HeightSorted {Hash : Type} (xs : List (FetchItem Hash)) : Prop :=
  List.Pairwise (fun a b => a.height ≤ b.height) xs

/-- Loop body of `splitAroundPivot` (`eth/downloader/downloader.go` lines 1841-1851). -/
def splitAroundPivotLoop {Hash : Type} (pivot : Nat) :
    List (FetchItem Hash) → SplitResult Hash → SplitResult Hash
  | [], acc => acc
  | r :: rest, acc =>
    let next :=
      if r.height < pivot then
        { acc with before := acc.before ++ [r] }
      else if r.height = pivot then
        { acc with pivot := some r }
      else
        { acc with after := acc.after ++ [r] }
    splitAroundPivotLoop pivot rest next

/-- Exact model of `splitAroundPivot` including the empty and `lastNum < pivot`
    fast paths (`eth/downloader/downloader.go` lines 1832-1853). -/
def splitAroundPivot {Hash : Type} (pivot : Nat) (results : List (FetchItem Hash)) :
    SplitResult Hash :=
  match results.getLast? with
  | none => ⟨none, [], []⟩
  | some last =>
    if last.height < pivot then
      ⟨none, results, []⟩
    else
      splitAroundPivotLoop pivot results ⟨none, [], []⟩

theorem layoutPivotRules :
    nodeFsMinFullBlocks = 64 ∧
    nodeFsHeaderForceVerify = 24 ∧
    nodeFsHeaderCheckFrequency = 1 ∧
    nodeReorgProtHeaderDelay = 2 ∧
    nodeFsHeaderSafetyNet = 2048 ∧
    splitRoutesPostPivotToFullImport = true := by
  decide

private theorem sortedLastBound {Hash : Type} {xs : List (FetchItem Hash)} {last : FetchItem Hash}
    (hsort : HeightSorted xs) (hlast : xs.getLast? = some last) :
    ∀ x ∈ xs, x.height ≤ last.height := by
  induction xs with
  | nil => simp at hlast
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp at hlast
      subst hlast
      intro x hx
      simp at hx
      subst hx
      exact Nat.le_refl _
    | cons b tail =>
      rw [List.getLast?_cons_cons] at hlast
      have ⟨hab, htail⟩ := List.pairwise_cons.mp hsort
      have hrec := ih htail hlast
      intro x hx
      rw [List.mem_cons] at hx
      cases hx with
      | inl heq =>
        subst heq
        have hbLast : b.height ≤ last.height := hrec b (by simp)
        have hxLeB : x.height ≤ b.height := hab b (by simp)
        omega
      | inr hmem =>
        exact hrec x hmem

private theorem splitLoopInvariants {Hash : Type} (pivot : Nat)
    (xs : List (FetchItem Hash)) (acc : SplitResult Hash)
    (hb : ∀ x ∈ acc.before, x.height < pivot)
    (hp : ∀ p, acc.pivot = some p → p.height = pivot)
    (ha : ∀ x ∈ acc.after, x.height > pivot) :
    let res := splitAroundPivotLoop pivot xs acc
    (∀ x ∈ res.before, x.height < pivot) ∧
    (∀ p, res.pivot = some p → p.height = pivot) ∧
    (∀ x ∈ res.after, x.height > pivot) := by
  induction xs generalizing acc with
  | nil => exact ⟨hb, hp, ha⟩
  | cons r rest ih =>
    unfold splitAroundPivotLoop
    dsimp only
    by_cases hlt : r.height < pivot
    · simp only [hlt, ↓reduceIte]
      apply ih
      · intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        cases hx with
        | inl h => exact hb x h
        | inr h => subst h; exact hlt
      · exact hp
      · exact ha
    · simp only [hlt, ↓reduceIte]
      by_cases heq : r.height = pivot
      · simp only [heq, ↓reduceIte]
        apply ih
        · exact hb
        · intro p hpeq
          simp at hpeq
          subst hpeq
          exact heq
        · exact ha
      · simp only [heq, ↓reduceIte]
        apply ih
        · exact hb
        · exact hp
        · intro x hx
          rw [List.mem_append, List.mem_singleton] at hx
          cases hx with
          | inl h => exact ha x h
          | inr h => subst h; omega

private theorem splitLoopAfterCompleteness {Hash : Type} (pivot : Nat)
    (xs : List (FetchItem Hash)) (acc : SplitResult Hash) :
    ∀ x, (x ∈ acc.after ∨ (x ∈ xs ∧ x.height > pivot)) →
      x ∈ (splitAroundPivotLoop pivot xs acc).after := by
  induction xs generalizing acc with
  | nil =>
    intro x hx
    cases hx with
    | inl h => exact h
    | inr h => cases h.1
  | cons r rest ih =>
    intro x hx
    unfold splitAroundPivotLoop
    dsimp only
    by_cases hlt : r.height < pivot
    · simp only [hlt, ↓reduceIte]
      apply ih
      cases hx with
      | inl h => exact Or.inl h
      | inr h =>
        rw [List.mem_cons] at h
        cases h.1 with
        | inl heq => subst heq; omega
        | inr hmem => exact Or.inr ⟨hmem, h.2⟩
    · simp only [hlt, ↓reduceIte]
      by_cases heq : r.height = pivot
      · simp only [heq, ↓reduceIte]
        apply ih
        cases hx with
        | inl h => exact Or.inl h
        | inr h =>
          rw [List.mem_cons] at h
          cases h.1 with
          | inl hxr => subst hxr; omega
          | inr hmem => exact Or.inr ⟨hmem, h.2⟩
      · simp only [heq, ↓reduceIte]
        apply ih
        cases hx with
        | inl h => exact Or.inl (List.mem_append_left [r] h)
        | inr h =>
          rw [List.mem_cons] at h
          cases h.1 with
          | inl hxr =>
            subst hxr
            exact Or.inl (List.mem_append_right _ (by simp))
          | inr hmem => exact Or.inr ⟨hmem, h.2⟩

/-- Every block routed to snap-sync receipt insertion (`before`) is strictly
    below the pivot height. -/
theorem splitBeforeBound {Hash : Type} (pivot : Nat) (results : List (FetchItem Hash))
    (hsort : HeightSorted results) :
    ∀ x ∈ (splitAroundPivot pivot results).before, x.height < pivot := by
  unfold splitAroundPivot
  cases hlast : results.getLast? with
  | none =>
    intro x hx
    cases hx
  | some last =>
    dsimp only
    by_cases hlt : last.height < pivot
    · simp only [hlt, ↓reduceIte]
      intro x hx
      have hle := sortedLastBound hsort hlast x hx
      omega
    · simp only [hlt, ↓reduceIte]
      exact (splitLoopInvariants pivot results ⟨none, [], []⟩
        (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)).1

/-- Any pivot returned by `splitAroundPivot` has exact height `pivot`. -/
theorem splitPivotExact {Hash : Type} (pivot : Nat) (results : List (FetchItem Hash))
    (p : FetchItem Hash) (hp : (splitAroundPivot pivot results).pivot = some p) :
    p.height = pivot := by
  unfold splitAroundPivot at hp
  cases hlast : results.getLast? with
  | none =>
    rw [hlast] at hp
    cases hp
  | some last =>
    rw [hlast] at hp
    dsimp only at hp
    by_cases hlt : last.height < pivot
    · simp only [hlt, ↓reduceIte] at hp
      cases hp
    · simp only [hlt, ↓reduceIte] at hp
      exact (splitLoopInvariants pivot results ⟨none, [], []⟩
        (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)).2.1 p hp

/-- Every block routed to `after` (full import via `InsertChain`) lies strictly
    above the pivot height. -/
theorem splitAfterBound {Hash : Type} (pivot : Nat) (results : List (FetchItem Hash)) :
    ∀ x ∈ (splitAroundPivot pivot results).after, x.height > pivot := by
  unfold splitAroundPivot
  cases hlast : results.getLast? with
  | none =>
    intro x hx
    cases hx
  | some last =>
    dsimp only
    by_cases hlt : last.height < pivot
    · simp only [hlt, ↓reduceIte]
      intro x hx
      cases hx
    · simp only [hlt, ↓reduceIte]
      exact (splitLoopInvariants pivot results ⟨none, [], []⟩
        (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)).2.2

/-- In any height-sorted batch, every block strictly above the pivot is routed
    exclusively to `after` (full execution + `ValidateState`), never to
    `before` (`InsertReceiptChain`). -/
theorem noPostPivotInBefore {Hash : Type} (pivot : Nat) (results : List (FetchItem Hash))
    (hsort : HeightSorted results) (x : FetchItem Hash)
    (hmem : x ∈ results) (hgt : x.height > pivot) :
    x ∉ (splitAroundPivot pivot results).before ∧
    x ∈ (splitAroundPivot pivot results).after := by
  constructor
  · intro hbef
    have hlt := splitBeforeBound pivot results hsort x hbef
    omega
  · unfold splitAroundPivot
    cases hlast : results.getLast? with
    | none =>
      have hnil : results = [] := by
        cases results with
        | nil => rfl
        | cons _ _ => simp at hlast
      subst hnil
      cases hmem
    | some last =>
      dsimp only
      have hle := sortedLastBound hsort hlast x hmem
      have hnotLt : ¬ last.height < pivot := by omega
      simp only [hnotLt, ↓reduceIte]
      exact splitLoopAfterCompleteness pivot results ⟨none, [], []⟩ x (Or.inr ⟨hmem, hgt⟩)

/-! ## Stale Pivot Advancement and Every-Seal Verification -/

/-- Height at which `processSnapSyncContent` declares `pivot` stale and moves
    it forward (`eth/downloader/downloader.go` line 1783). -/
def stalePivotTrigger (pivot : Nat) : Nat :=
  pivot + 2 * nodeFsMinFullBlocks - nodeReorgProtHeaderDelay

/-- New pivot height selected when `latest.Number >= stalePivotTrigger pivot`
    (`eth/downloader/downloader.go` line 1784). -/
def movedPivot (latestHeight : Nat) : Nat :=
  latestHeight - nodeFsMinFullBlocks + nodeReorgProtHeaderDelay

theorem stalePivotStrictlyAdvances (pivot latestHeight : Nat)
    (htrig : latestHeight ≥ stalePivotTrigger pivot) :
    movedPivot latestHeight ≥ pivot + nodeFsMinFullBlocks ∧
    movedPivot latestHeight > pivot := by
  unfold stalePivotTrigger movedPivot nodeFsMinFullBlocks nodeReorgProtHeaderDelay at *
  omega

theorem stalePivotLeavesFullWindow (pivot latestHeight : Nat)
    (htrig : latestHeight ≥ stalePivotTrigger pivot) :
    latestHeight - movedPivot latestHeight =
      nodeFsMinFullBlocks - nodeReorgProtHeaderDelay := by
  unfold stalePivotTrigger movedPivot nodeFsMinFullBlocks nodeReorgProtHeaderDelay at *
  omega

/-- Because `fsHeaderCheckFrequency = 1` on Ghost, every header seal is
    checked during snap sync (`eth/downloader/seal_check_test.go`). -/
theorem everySealChecked (idx : Nat) :
    idx % nodeFsHeaderCheckFrequency = 0 := by
  exact Nat.mod_one idx

/-! ## Active Chain Prefix, Pivot Transition and Reorg Invariants -/

inductive ImportKind where
  | genesis
  | snapReceipt
  | snapPivot
  | fullValidated
  deriving DecidableEq, Repr

structure BlockEntry where
  height : Nat
  blockHash : Nat
  parentHash : Nat
  kind : ImportKind
  stateValidated : Bool
  deriving DecidableEq, Repr

structure ChainState where
  pivotHeight : Nat
  pivotCommitted : Bool
  headHeight : Nat
  canonical : List BlockEntry
  deriving DecidableEq, Repr

/-- Core pivot-boundary invariant:
    1. Every canonical block strictly above `pivotHeight` was imported via
       full execution (`Process` + `ValidateState`).
    2. Before the pivot is committed, no canonical block lies above
       `pivotHeight` (post-pivot items stay queued until `commitPivotBlock`). -/
def SuffixValidated (cs : ChainState) : Prop :=
  (∀ b ∈ cs.canonical, b.height > cs.pivotHeight →
      b.kind = .fullValidated ∧ b.stateValidated = true) ∧
  (cs.pivotCommitted = false → ∀ b ∈ cs.canonical, b.height ≤ cs.pivotHeight)

/-- Genesis state for full sync from block 0 (effective pivot 0, committed). -/
def genesisFullSync (gHash : Nat) : ChainState :=
  { pivotHeight := 0
    pivotCommitted := true
    headHeight := 0
    canonical := [⟨0, gHash, 0, .genesis, true⟩] }

/-- Genesis state starting a snap sync targeting pivot height `P`. -/
def genesisSnapSync (P gHash : Nat) : ChainState :=
  { pivotHeight := P
    pivotCommitted := false
    headHeight := 0
    canonical := [⟨0, gHash, 0, .genesis, true⟩] }

/-- Legal chain transitions in `eth/downloader/downloader.go`, `core/blockchain.go`
    and `eth/sync.go`. -/
inductive ChainStep : ChainState → ChainState → Prop where
  | snapReceipts (cs : ChainState) (batch : List BlockEntry) :
      cs.pivotCommitted = false →
      (∀ b ∈ batch, b.height < cs.pivotHeight ∧ b.kind = .snapReceipt) →
      ChainStep cs { cs with canonical := cs.canonical ++ batch }
  | moveStalePivot (cs : ChainState) (latestHeight : Nat) :
      cs.pivotCommitted = false →
      latestHeight ≥ stalePivotTrigger cs.pivotHeight →
      ChainStep cs { cs with pivotHeight := movedPivot latestHeight }
  | commitPivot (cs : ChainState) (pivotBlock : BlockEntry) :
      cs.pivotCommitted = false →
      pivotBlock.height = cs.pivotHeight →
      pivotBlock.kind = .snapPivot →
      ChainStep cs
        { pivotHeight := cs.pivotHeight
          pivotCommitted := true
          headHeight := cs.pivotHeight
          canonical := cs.canonical ++ [pivotBlock] }
  | fullImport (cs : ChainState) (added : List BlockEntry) (newHead : Nat) :
      cs.pivotCommitted = true →
      (∀ b ∈ added, b.kind = .fullValidated ∧ b.stateValidated = true) →
      ChainStep cs { cs with headHeight := newHead, canonical := cs.canonical ++ added }
  | reorgAbovePivot (cs : ChainState) (fork : Nat) (branch : List BlockEntry) (newHead : Nat) :
      cs.pivotCommitted = true →
      fork ≥ cs.pivotHeight →
      (∀ b ∈ branch, b.height > fork ∧ b.kind = .fullValidated ∧ b.stateValidated = true) →
      ChainStep cs
        { cs with
          headHeight := newHead
          canonical := cs.canonical.filter (fun b => decide (b.height ≤ fork)) ++ branch }
  | reorgAcrossFullReexec (cs : ChainState) (anchor : Nat) (branch : List BlockEntry) (newHead : Nat) :
      anchor ≤ cs.pivotHeight →
      (∀ b ∈ branch, b.height > anchor ∧ b.kind = .fullValidated ∧ b.stateValidated = true) →
      ChainStep cs
        { pivotHeight := anchor
          pivotCommitted := true
          headHeight := newHead
          canonical := cs.canonical.filter (fun b => decide (b.height ≤ anchor)) ++ branch }
  | reorgBelowRewindResnap (cs : ChainState) (fork newPivot : Nat) :
      fork < cs.pivotHeight →
      fork ≤ newPivot →
      ChainStep cs
        { pivotHeight := newPivot
          pivotCommitted := false
          headHeight := fork
          canonical := cs.canonical.filter (fun b => decide (b.height ≤ fork)) }

/-- Multi-step execution trace of sync and reorg transitions. -/
inductive ChainTrace : ChainState → ChainState → Prop where
  | refl (cs : ChainState) : ChainTrace cs cs
  | step {a b c : ChainState} : ChainTrace a b → ChainStep b c → ChainTrace a c

theorem genesisFullSyncValid (gHash : Nat) :
    SuffixValidated (genesisFullSync gHash) := by
  constructor
  · intro b hb hgt
    simp [genesisFullSync] at hb hgt
    subst hb
    simp at hgt
  · intro hfalse
    simp [genesisFullSync] at hfalse

theorem genesisSnapSyncValid (P gHash : Nat) :
    SuffixValidated (genesisSnapSync P gHash) := by
  constructor
  · intro b hb hgt
    simp [genesisSnapSync] at hb hgt
    subst hb
    simp at hgt
  · intro _ b hb
    simp [genesisSnapSync] at hb
    subst hb
    exact Nat.zero_le P

theorem stepPreservesSuffixValidated {cs cs' : ChainState}
    (hinv : SuffixValidated cs) (hstep : ChainStep cs cs') :
    SuffixValidated cs' := by
  cases hstep with
  | snapReceipts batch huncom hbatch =>
    constructor
    · intro b hb hgt
      dsimp only at hb hgt
      rw [List.mem_append] at hb
      cases hb with
      | inl hmem => exact hinv.1 b hmem hgt
      | inr hmem =>
        have hlt := (hbatch b hmem).1
        omega
    · intro _ b hb
      dsimp only at hb ⊢
      rw [List.mem_append] at hb
      cases hb with
      | inl hmem => exact hinv.2 huncom b hmem
      | inr hmem =>
        have hlt := (hbatch b hmem).1
        omega
  | moveStalePivot latest huncom htrig =>
    have hadv := (stalePivotStrictlyAdvances cs.pivotHeight latest htrig).2
    constructor
    · intro b hb hgt
      dsimp only at hb hgt
      have hle := hinv.2 huncom b hb
      omega
    · intro _ b hb
      dsimp only at hb ⊢
      have hle := hinv.2 huncom b hb
      omega
  | commitPivot pblk huncom hpHeight _ =>
    constructor
    · intro b hb hgt
      dsimp only at hb hgt
      rw [List.mem_append, List.mem_singleton] at hb
      cases hb with
      | inl hmem => exact hinv.1 b hmem hgt
      | inr heq =>
        subst heq
        omega
    · intro hfalse
      cases hfalse
  | fullImport added _ hcom hadded =>
    constructor
    · intro b hb hgt
      dsimp only at hb hgt
      rw [List.mem_append] at hb
      cases hb with
      | inl hmem => exact hinv.1 b hmem hgt
      | inr hmem => exact hadded b hmem
    · intro hfalse
      dsimp only at hfalse
      rw [hcom] at hfalse
      cases hfalse
  | reorgAbovePivot fork branch _ hcom hfork hbranch =>
    constructor
    · intro b hb hgt
      dsimp only at hb hgt
      rw [List.mem_append] at hb
      cases hb with
      | inl hmem =>
        rw [List.mem_filter] at hmem
        exact hinv.1 b hmem.1 hgt
      | inr hmem =>
        exact (hbranch b hmem).2
    · intro hfalse
      dsimp only at hfalse
      rw [hcom] at hfalse
      cases hfalse
  | reorgAcrossFullReexec anchor branch _ hanc hbranch =>
    constructor
    · intro b hb hgt
      dsimp only at hb hgt
      rw [List.mem_append] at hb
      cases hb with
      | inl hmem =>
        rw [List.mem_filter] at hmem
        have hle : b.height ≤ anchor := of_decide_eq_true hmem.2
        omega
      | inr hmem =>
        exact (hbranch b hmem).2
    · intro hfalse
      cases hfalse
  | reorgBelowRewindResnap fork newPivot _ hfn =>
    constructor
    · intro b hb hgt
      dsimp only at hb hgt
      rw [List.mem_filter] at hb
      have hle : b.height ≤ fork := of_decide_eq_true hb.2
      omega
    · intro _ b hb
      dsimp only at hb ⊢
      rw [List.mem_filter] at hb
      have hle : b.height ≤ fork := of_decide_eq_true hb.2
      omega

theorem tracePreservesSuffixValidated {cs cs' : ChainState}
    (hinv : SuffixValidated cs) (htrace : ChainTrace cs cs') :
    SuffixValidated cs' := by
  induction htrace with
  | refl => exact hinv
  | step _ hstep ih => exact stepPreservesSuffixValidated ih hstep

/-- Every canonical block at height `h > pivotHeight` in any state reachable
    from genesis (via snap sync or full sync) must pass full execution and
    post-state validation (`ValidateState`). -/
theorem postPivotMustValidate {start cs : ChainState}
    (hstart : SuffixValidated start) (htrace : ChainTrace start cs)
    (b : BlockEntry) (hb : b ∈ cs.canonical) (hgt : b.height > cs.pivotHeight) :
    b.kind = .fullValidated ∧ b.stateValidated = true :=
  (tracePreservesSuffixValidated hstart htrace).1 b hb hgt

/-- No canonical block strictly above an accepted pivot can skip `ValidateState`
    or enter via snap-sync receipt insertion. -/
theorem noPostPivotSkip {start cs : ChainState}
    (hstart : SuffixValidated start) (htrace : ChainTrace start cs)
    (b : BlockEntry) (hb : b ∈ cs.canonical) (hgt : b.height > cs.pivotHeight) :
    b.stateValidated ≠ false ∧ b.kind ≠ .snapReceipt := by
  have ⟨hkind, hval⟩ := postPivotMustValidate hstart htrace b hb hgt
  simp [hkind, hval]

/-- Reorganizations above, across (via full re-execution) or below (via rewind
    and re-snap) the pivot preserve the active-suffix full-validation invariant
    and, for full re-execution across `P`, also keep every block above the old
    pivot `P` fully validated. -/
theorem reorgAcrossValidatesOldSuffix {cs : ChainState} (anchor : Nat)
    (branch : List BlockEntry) (newHead : Nat)
    (hinv : SuffixValidated cs)
    (hanc : anchor ≤ cs.pivotHeight)
    (hbranch : ∀ b ∈ branch, b.height > anchor ∧ b.kind = .fullValidated ∧ b.stateValidated = true) :
    let cs' : ChainState :=
      { pivotHeight := anchor
        pivotCommitted := true
        headHeight := newHead
        canonical := cs.canonical.filter (fun b => decide (b.height ≤ anchor)) ++ branch }
    SuffixValidated cs' ∧
    (∀ b ∈ cs'.canonical, b.height > cs.pivotHeight →
      b.kind = .fullValidated ∧ b.stateValidated = true) := by
  have hstep : ChainStep cs
      { pivotHeight := anchor
        pivotCommitted := true
        headHeight := newHead
        canonical := cs.canonical.filter (fun b => decide (b.height ≤ anchor)) ++ branch } :=
    .reorgAcrossFullReexec cs anchor branch newHead hanc hbranch
  have hpost := stepPreservesSuffixValidated hinv hstep
  refine ⟨hpost, ?_⟩
  intro b hb hgt
  exact hpost.1 b hb (by dsimp only; omega)

/-- Decidable check equivalent to `SuffixValidated`. -/
def suffixValidatedBool (cs : ChainState) : Bool :=
  cs.canonical.all (fun b =>
    if b.height > cs.pivotHeight then
      (b.kind == .fullValidated) && b.stateValidated
    else
      true) &&
  (if cs.pivotCommitted then true
   else cs.canonical.all (fun b => decide (b.height ≤ cs.pivotHeight)))

theorem suffixValidatedBoolIff (cs : ChainState) :
    suffixValidatedBool cs = true ↔ SuffixValidated cs := by
  unfold suffixValidatedBool SuffixValidated
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro b hb hgt
      have hb' := h1 b hb
      simp only [hgt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hb'
      exact hb'
    · intro hfalse b hb
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at h2
      exact h2 b hb
  · rintro ⟨h1, h2⟩
    constructor
    · intro b hb
      by_cases hgt : b.height > cs.pivotHeight
      · have ⟨hk, hv⟩ := h1 b hb hgt
        simp [hgt, hk, hv]
      · simp [hgt]
    · cases hcom : cs.pivotCommitted
      · simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, decide_eq_true_eq]
        exact h2 hcom
      · simp

end Ghost.Miner

#print axioms Ghost.Miner.layoutPivotRules
#print axioms Ghost.Miner.splitBeforeBound
#print axioms Ghost.Miner.splitPivotExact
#print axioms Ghost.Miner.splitAfterBound
#print axioms Ghost.Miner.noPostPivotInBefore
#print axioms Ghost.Miner.stalePivotStrictlyAdvances
#print axioms Ghost.Miner.stalePivotLeavesFullWindow
#print axioms Ghost.Miner.everySealChecked
#print axioms Ghost.Miner.genesisFullSyncValid
#print axioms Ghost.Miner.genesisSnapSyncValid
#print axioms Ghost.Miner.stepPreservesSuffixValidated
#print axioms Ghost.Miner.tracePreservesSuffixValidated
#print axioms Ghost.Miner.postPivotMustValidate
#print axioms Ghost.Miner.noPostPivotSkip
#print axioms Ghost.Miner.reorgAcrossValidatesOldSuffix
#print axioms Ghost.Miner.suffixValidatedBoolIff
