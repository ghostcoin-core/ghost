import DataStream

namespace Ghost.DataRecovery
open Ghost.Recovery

-- A frame supplies observations at the native primitive boundaries.
-- computed roots are observed even for a block with no selected logs.
structure Frame where
  boundary : Boundary
  parent : Nat
  headerOK : Bool
  receiptsOK : Bool
  events : List Event
  expected : Option (Nat × Nat)
  computed : Nat × Nat

def block (f : Frame) : Block := ⟨f.boundary,f.parent,entries f.events⟩

structure Plan where
  network : Nat
  chainId : Nat
  tip : Boundary
  hashAt : Nat → Option Nat
  height : Nat
  available : Bool
  settledRoot : Nat
  markerRoot : Nat
  path : Nat → Nat

def chain (q : Plan) : Selection := ⟨q.tip,q.hashAt,fun _ => true⟩

structure State where
  boundary : Boundary
  scan : Scan
  index : Index
  roots : Nat × Nat

inductive Error where
  | chain | header | receipt | marker (e : Fault) | tree | spends
  | settled | note (e : NoteFault)
  deriving DecidableEq

structure Run where
  state : State
  error : Option Error

def link (q : Plan) (s : State) (f : Frame) : Option Error :=
  if s.boundary.height + 1 ≥ 2^64 then some .chain
  else if !f.headerOK then some .header
  else if f.boundary.height ≠ s.boundary.height + 1 || f.parent ≠ s.boundary.hash ||
      !compatible (chain q) f.boundary then some .chain
  else none

def checkBlock (decoded : Bool) (failure : Option Fault)
    (expected : Option (Nat × Nat)) (computed : Nat × Nat) : Option Error :=
  if !decoded then some .receipt
  else if let some e := failure then some (.marker e)
  else match expected with
    | none => some .chain
    | some pair =>
      if computed.1 ≠ pair.1 then some .tree
      else if computed.2 ≠ pair.2 then some .spends
      else none

theorem checkedIff {failure : Option Fault} : checkBlock decoded failure expected computed = none ↔
    decoded = true ∧ failure = none ∧ expected = some computed := by
  cases decoded <;> cases failure <;> cases expected <;> simp [checkBlock] <;> grind

theorem receiptFirst (e : Fault) (roots : Nat × Nat) :
    checkBlock false (some e) none roots = some .receipt ∧
    checkBlock true (some e) none roots = some (.marker e) ∧
    checkBlock true none none roots = some .chain := by
  exact ⟨rfl,rfl,rfl⟩

def step (pred : Predecessor) (q : Plan) (s : State) (f : Frame) : Run :=
  match link q s f with
  | some e => ⟨s,some e⟩
  | none =>
    if !f.receiptsOK then ⟨s,some .receipt⟩ else
    let batch := readBatch f.boundary.height q.height s.scan f.events
    let a := insertAll pred s.index batch.2
    ⟨⟨f.boundary,batch.1.getD s.scan,a.index,f.computed⟩,
      checkBlock batch.1.isSome a.failure f.expected f.computed⟩

def replay (pred : Predecessor) (q : Plan) (s : State) : List Frame → Run
  | [] => ⟨s,none⟩
  | f :: fs =>
    let one := step pred q s f
    if one.error.isSome then one else replay pred q one.state fs

variable {pred : Predecessor} {q : Plan} {s t : State} {f : Frame} {fs : List Frame}

theorem linkIff : link q s f = none ↔
    f.headerOK = true ∧ s.boundary.height+1 < 2^64 ∧
      next s.boundary (block f) ∧ consistent (chain q) f.boundary := by
  rw [←compatIff]
  simp [link,next,block]
  grind

theorem acceptedBlock : (step pred q s f).error = none ↔
    link q s f = none ∧ f.receiptsOK = true ∧
    (readBatch f.boundary.height q.height s.scan f.events).1.isSome = true ∧
    (insertAll pred s.index (entries f.events)).failure = none ∧ f.expected = some f.computed := by
  cases e : link q s f with
  | some err => simp [step,e]
  | none =>
    cases ok : f.receiptsOK with
    | false => simp [step,e,ok]
    | true =>
      cases decoded : (readBatch f.boundary.height q.height s.scan f.events).1 with
      | none => simp [step,e,ok,checkedIff,decoded]
      | some scan => simp [step,e,ok,checkedIff,decoded,allCallbacks decoded]

theorem wroteBlock (ok : (step pred q s f).error = none) :
    (step pred q s f).state.boundary = f.boundary ∧
    (step pred q s f).state.roots = f.computed ∧
    Writes pred s.index (entries f.events) (step pred q s f).state.index := by
  obtain ⟨linked,valid,read,accepted,_⟩ := acceptedBlock.mp ok
  obtain ⟨_,decoded⟩ := Option.isSome_iff_exists.mp read
  simp only [step,linked,valid,Bool.not_true,Bool.false_eq_true,if_false,allCallbacks decoded]
  exact ⟨trivial,trivial,successfulWrites accepted⟩

theorem throughPublicBlock (ok : (step pred q s f).error = none)
    (freeze : q.height ≤ s.boundary.height) (empty : s.scan.items = []) :
    (step pred q s f).state.scan.items = [] ∧
    (step pred q s f).state.scan.pending = s.scan.pending ∧
    q.height ≤ (step pred q s f).state.boundary.height := by
  obtain ⟨linked,valid,read,_⟩ := acceptedBlock.mp ok
  obtain ⟨_,decoded⟩ := Option.isSome_iff_exists.mp read
  have height : f.boundary.height = s.boundary.height + 1 := (linkIff.mp linked).2.2.1.1
  simp only [step,linked,valid,Bool.not_true,Bool.false_eq_true,if_false,decoded,Option.getD_some]
  have pair := ignoredAfterFreeze decoded (by omega) empty
  exact ⟨pair.1,pair.2,by omega⟩

theorem partialStep (pred : Predecessor) (q : Plan) (s : State) (f : Frame) :
    ∃ rows, Writes pred s.index rows (step pred q s f).state.index := by
  cases e : link q s f with
  | some err => exact ⟨[], by rw [step,e]; exact .start⟩
  | none =>
    cases valid : f.receiptsOK with
    | false => exact ⟨[],by simp [step,e,valid]; exact .start⟩
    | true =>
      simp only [step,e,valid,Bool.not_true,Bool.false_eq_true,if_false]
      obtain ⟨rows,w,_⟩ := exactAttempt pred s.index
        (readBatch f.boundary.height q.height s.scan f.events).2
      exact ⟨rows,w⟩

theorem partialReplay (pred : Predecessor) (q : Plan) (s : State) (fs : List Frame) :
    ∃ rows, Writes pred s.index rows (replay pred q s fs).state.index := by
  induction fs generalizing s with
  | nil => exact ⟨[],.start⟩
  | cons f fs ih =>
    obtain ⟨rows,w⟩ := partialStep pred q s f
    rw [replay]
    split
    · exact ⟨rows,w⟩
    obtain ⟨more,k⟩ := ih (step pred q s f).state
    exact ⟨rows ++ more,composeWrites w k⟩

theorem replayCons (ok : (replay pred q s (f::fs)).error = none) :
    (step pred q s f).error = none ∧
    replay pred q s (f::fs) = replay pred q (step pred q s f).state fs := by
  simp only [replay] at ok ⊢
  cases e : (step pred q s f).error <;> simp_all

theorem replayed (ok : (replay pred q s fs).error = none) :
    let result := (replay pred q s fs).state
    Linked s.boundary (fs.map block) result.boundary ∧
    (∀ b ∈ fs.map block, consistent (chain q) b.atBlock) ∧
    Writes pred s.index (logs (fs.map block)) result.index := by
  induction fs generalizing s with
  | nil => exact ⟨.empty _,by simp,.start⟩
  | cons f fs ih =>
    obtain ⟨one,tail⟩ := replayCons ok
    rw [tail] at ok ⊢
    obtain ⟨path,all,writes⟩ := ih ok
    obtain ⟨_,_,edge,height⟩ := linkIff.mp (acceptedBlock.mp one).1
    obtain ⟨endPoint,_,written⟩ := wroteBlock one
    rw [endPoint] at path
    refine ⟨.step edge path,?_,composeWrites written writes⟩
    intro b mem
    rcases List.mem_cons.mp mem with first | later
    · subst b; exact height
    exact all b later

theorem replayFrozen (ok : (replay pred q s fs).error = none)
    (freeze : q.height ≤ s.boundary.height) (empty : s.scan.items = []) :
    (replay pred q s fs).state.scan.items = [] ∧
    (replay pred q s fs).state.scan.pending = s.scan.pending := by
  induction fs generalizing s with
  | nil => exact ⟨empty,rfl⟩
  | cons f fs ih =>
    obtain ⟨one,tail⟩ := replayCons ok
    rw [tail] at ok ⊢
    obtain ⟨noItems,same,later⟩ := throughPublicBlock one freeze empty
    obtain ⟨result,keep⟩ := ih ok later noItems
    exact ⟨result,keep.trans same⟩

#print axioms checkedIff
#print axioms receiptFirst
#print axioms linkIff
#print axioms acceptedBlock
#print axioms wroteBlock
#print axioms throughPublicBlock
#print axioms partialStep
#print axioms partialReplay
#print axioms replayCons
#print axioms replayed
#print axioms replayFrozen

end Ghost.DataRecovery
