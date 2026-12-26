import DataReplay

namespace Ghost.DataRecovery
open Ghost.Recovery

def entryGate (network : Nat) (q : Plan) (s : State) : Option Error :=
  if checkNetwork q.network network q.height s.boundary.height then some .chain
  else if !q.available then some .settled
  else if !compatible (chain q) s.boundary then some .chain
  else none

def finalGate (q : Plan) (atHeight tip : State) : Option Error :=
  if tip.boundary ≠ q.tip then some .chain
  else if !selected atHeight.boundary.height q.height then some .settled
  else if atHeight.roots.1 ≠ q.settledRoot then some .tree
  else if tip.roots.2 ≠ q.markerRoot then some .spends
  else if let some e := tip.scan.pending then some (.note e)
  else if 0 ∈ atHeight.scan.items.map Opening.marker then some (.marker .zero)
  else none

def view (q : Plan) : View := ⟨q.chainId,q.settledRoot,⟨q.network,q.tip.hash⟩,q.path⟩
def freeze (s : State) : State := {s with scan := {s.scan with items := []}}
def window (q : Plan) (s : State) (fs : List Frame) := fs.take (q.height - s.boundary.height)
def suffix (q : Plan) (s : State) (fs : List Frame) := fs.drop (q.height - s.boundary.height)

-- Split the same visit at the target. A zero sized window selects the
-- saved boundary itself. No tail is saved just because it was visited.
structure Trial where
  first : Run
  last : Run

def runTrial (pred : Predecessor) (q : Plan) (s : State) (fs : List Frame) : Trial :=
  let first := replay pred q s (window q s fs)
  ⟨first,replay pred q (freeze first.state) (suffix q s fs)⟩

def failureOf (network : Nat) (q : Plan) (s : State) (tr : Trial) : Option Error :=
  entryGate network q s <|> tr.first.error <|> tr.last.error <|> finalGate q tr.first.state tr.last.state

-- Rust only evaluates the suffix if all earlier checks succeed.
def touched (network : Nat) (q : Plan) (s : State) (tr : Trial) : Index :=
  if (entryGate network q s).isSome then s.index
  else if tr.first.error.isSome then tr.first.state.index else tr.last.state.index

structure Result where
  saved : State
  error : Option Error
  rows : List Record

def endTrial (pred : Predecessor) (network : Nat) (q : Plan) (s : State) (tr : Trial) : Result :=
  let err := failureOf network q s tr
  let save := if err.isSome then s else tr.first.state
  let kept := rewindTo pred (touched network q s tr) save.index.purposes.length
  let rows := if err.isSome then []
    else tr.first.state.scan.items.map (record (view q) tr.last.state.index)
  ⟨{save with index := kept}, err, rows⟩

def refresh (pred : Predecessor) (network : Nat) (q : Plan) (s : State) (fs : List Frame) :=
  endTrial pred network q s (runTrial pred q s fs)

def genesis (hash root marker : Nat) : State :=
  ⟨⟨0,hash⟩,{},initial,(root,marker)⟩

variable {network : Nat} {q : Plan} {s t : State} {tr : Trial} {pred : Predecessor}
  {fs : List Frame} {xs : Spends}

theorem entryIff : entryGate network q s = none ↔
    q.network = network ∧ s.boundary.height ≤ q.height ∧ q.available = true ∧
    consistent (chain q) s.boundary := by
  rw [← compatIff]
  simp [entryGate,checkNetwork]
  grind

theorem finalIff : finalGate q s t = none ↔
    t.boundary = q.tip ∧ s.boundary.height = q.height ∧ s.roots.1 = q.settledRoot ∧
    t.roots.2 = q.markerRoot ∧ t.scan.pending = none ∧ 0 ∉ s.scan.items.map Opening.marker := by
  cases p : t.scan.pending <;> simp [finalGate,p,selected,-List.mem_map] <;> grind

theorem successIff : failureOf network q s tr = none ↔
    entryGate network q s = none ∧ tr.first.error = none ∧ tr.last.error = none ∧
    finalGate q tr.first.state tr.last.state = none := by
  simp [failureOf]

theorem attemptedWrites (pred : Predecessor) (network : Nat) (q : Plan) (s : State) (fs : List Frame) :
    ∃ ys, Writes pred s.index ys (touched network q s (runTrial pred q s fs)) := by
  dsimp only [runTrial,touched]
  split
  · exact ⟨[],.start⟩
  obtain ⟨first,part⟩ := partialReplay pred q s (window q s fs)
  split
  · exact ⟨first,part⟩
  obtain ⟨last,tail⟩ := partialReplay pred q (freeze (replay pred q s (window q s fs)).state) (suffix q s fs)
  exact ⟨first ++ last,composeWrites part tail⟩

theorem failureRetainsEverything (aligned : Aligned s.index xs)
    (bad : (refresh pred network q s fs).error = some issue) :
    (refresh pred network q s fs).saved = s ∧ (refresh pred network q s fs).rows = [] := by
  change failureOf network q s (runTrial pred q s fs) = some issue at bad
  obtain ⟨_,writes⟩ := attemptedWrites pred network q s fs
  simp [refresh,endTrial,bad,undoWrites aligned writes]

theorem successRetainsSelection (aligned : Aligned s.index xs)
    (ok : (refresh pred network q s fs).error = none) :
    let trial := runTrial pred q s fs
    (refresh pred network q s fs).saved = trial.first.state ∧
    records (view q) trial.last.state.index trial.first.state.scan.items =
      some (refresh pred network q s fs).rows := by
  change failureOf network q s (runTrial pred q s fs) = none at ok
  obtain ⟨beginOK,first,last,final⟩ := successIff.mp ok
  have w := (replayed (pred := pred) (q := q) (s := s) (fs := window q s fs) first).2.2
  have t := (replayed (pred := pred) (q := q) (s := freeze (runTrial pred q s fs).first.state)
    (fs := suffix q s fs) last).2.2
  have rewind : rewindTo pred (runTrial pred q s fs).last.state.index
      (runTrial pred q s fs).first.state.index.purposes.length = (runTrial pred q s fs).first.state.index :=
    undoWrites (writtenIndex aligned w) t
  have nozero := (finalIff.mp final).2.2.2.2.2
  simp [refresh,endTrial,ok,touched,beginOK,first,rewind,records,nozero]

theorem coversBoth (ok : (refresh pred network q s fs).error = none) :
    let trial := runTrial pred q s fs
    accept (chain q) s.boundary (fs.map block) = true ∧
    trial.first.state.boundary.height = q.height ∧ trial.last.state.boundary = q.tip ∧
    Writes pred s.index (logs ((window q s fs).map block)) trial.first.state.index ∧
    Writes pred s.index (logs (fs.map block)) trial.last.state.index ∧
    trial.first.state.scan.pending = none := by
  change failureOf network q s (runTrial pred q s fs) = none at ok
  obtain ⟨beginOK,first,last,final⟩ := successIff.mp ok
  obtain ⟨endPoint,height,_,_,pending,_⟩ := finalIff.mp final
  obtain ⟨initialPath,early,firstWrites⟩ :=
    replayed (pred := pred) (q := q) (s := s) (fs := window q s fs) first
  obtain ⟨tailPath,late,moreWrites⟩ :=
    replayed (pred := pred) (q := q) (s := freeze (runTrial pred q s fs).first.state)
      (fs := suffix q s fs) last
  have frozen := replayFrozen (pred := pred) (q := q) (s := freeze (runTrial pred q s fs).first.state)
      (fs := suffix q s fs) last (Nat.le_of_eq height.symm) rfl
  have eq : fs.map block = (window q s fs).map block ++ (suffix q s fs).map block := by
    rw [← List.map_append,window,suffix,List.take_append_drop]
  refine ⟨?_,height,endPoint,firstWrites,?_,frozen.2.symm.trans pending⟩
  · rw [eq,acceptIffRange]
    refine ⟨(entryIff.mp beginOK).2.2.2,?_,?_⟩
    · change Linked _ _ q.tip
      rw [← endPoint]
      exact splice initialPath tailPath
    intro b mem
    exact ⟨(List.mem_append.mp mem).elim (early b) (late b),rfl⟩
  · rw [eq,joins]
    exact composeWrites firstWrites moreWrites

theorem savedIndex (aligned : Aligned s.index xs) (ok : (refresh pred network q s fs).error = none) :
    let good := (refresh pred network q s fs).saved
    good.boundary.height = q.height ∧ good.scan.pending = none ∧
    Aligned good.index (xs ++ logs ((window q s fs).map block)) := by
  obtain ⟨_,height,_,writes,_,clear⟩ := coversBoth ok
  rw [(successRetainsSelection aligned ok).1]
  exact ⟨height,clear,writtenIndex aligned writes⟩

#print axioms entryIff
#print axioms finalIff
#print axioms successIff
#print axioms attemptedWrites
#print axioms failureRetainsEverything
#print axioms successRetainsSelection
#print axioms coversBoth
#print axioms savedIndex

end Ghost.DataRecovery
