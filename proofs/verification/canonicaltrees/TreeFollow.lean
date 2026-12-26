import TreeFork

namespace Ghost.CanonicalTrees

structure Sound (s : Local) : Prop where
  positive : 1 ≤ s.window
  bounded : s.journal.length ≤ s.window
  ordered : heights s.journal = List.range' (s.checkpoint+1) s.journal.length
  replay : ∃ initial, Journal initial s.journal s.current

def trial (s : Local) (q : Proof) (bs : List Block) (a : Nat) :=
  run q (begin s.current (disconnected s a)) bs

def displaced (s : Local) (a : Nat) := (disconnected s a).map fun c => c.block.hash

def checkpointHash (s : Local) (bs : List Block) (a floor : Nat) : Option Nat :=
  if floor ≤ a then hashAt s floor else bs[floor-a-1]?.map Block.hash

def retained (s : Local) (a floor : Nat) (incoming : List Connected) :=
  (s.journal.take (a-s.checkpoint)).drop (min floor a - s.checkpoint) ++
    incoming.filter fun e => remember e.block.height floor

inductive Report where
  | stop (decision : Decision)
  | refuse (height : Nat) (cause : Problem)
  | extended (size : Nat)
  | reorganised (ancestor : Nat) (lost : List Nat) (size : Nat)
  deriving DecidableEq

def publish (s : Local) (q : Proof) (bs : List Block) (a : Nat) (work : Run) : Local :=
  let floor := tailStart s.checkpoint q.tip s.window
  ⟨some q.network,floor,(checkpointHash s bs a floor).getD 0,
    retained s a floor work.entries,work.state,s.window⟩

def usingRunner (runner : Proof → Forest → List Block → Run)
    (s : Local) (q : Proof) (bs : List Block) : Report × Local :=
  match select s q bs with
  | .attach a =>
    let xs := disconnected s a
    let ancestor := begin s.current xs
    let work := runner q ancestor bs
    match work.error with
    | some (h,e) =>
      let previous := reconnect (rewind work.state (save ancestor)) xs
      (.refuse h e, {s with current := previous})
    | none =>
      let lost := displaced s a
      let code := if lost.isEmpty then Report.extended bs.length else .reorganised a lost bs.length
      (code,publish s q bs a work)
  | decision => (.stop decision,s)

def follow := usingRunner run

variable {s : Local} {q : Proof} {bs : List Block} {a : Nat}

theorem genesisSound (hash size) : Sound (genesis hash size) := by
  refine ⟨Nat.le_max_right _ _,Nat.zero_le _,rfl,{},.empty _⟩

theorem tipHeight (h : Sound s) : tip s = s.checkpoint + s.journal.length := by
  have eq := congrArg List.getLast? h.ordered
  rw [heights,List.getLast?_map,List.getLast?_range'] at eq
  rw [tip,eq]
  split <;> simp_all <;> omega

theorem indexedHash (lo : s.checkpoint ≤ h) (hi : h ≤ s.checkpoint + s.journal.length) :
    (hashAt s h).isSome = true := by
  by_cases start : h = s.checkpoint
  · simp [hashAt,start]
  have bound : h - (s.checkpoint+1) < s.journal.length := by omega
  simp [hashAt,start,show ¬ h < s.checkpoint + 1 by omega,bound]

theorem checkpointAvailable (h : Sound s) (go : select s q bs = .attach a) :
    let floor := tailStart s.checkpoint q.tip s.window
    (checkpointHash s bs a floor).isSome = true := by
  obtain ⟨_,hit,_,_,order⟩ := attachIff.mp go
  obtain ⟨start,_,old,fresh,_⟩ := (greatest hit).1
  rw [tipHeight h] at old
  have count := (orderedIff.mp order).1
  dsimp only [checkpointHash,tailStart]
  split
  · apply indexedHash <;> omega
  simp; omega

theorem priorSplit (h : Sound s) (a : Nat) :
    ∃ base, Journal base (s.journal.take (a-s.checkpoint)) (begin s.current (disconnected s a)) ∧
      Journal (begin s.current (disconnected s a)) (disconnected s a) s.current := by
  obtain ⟨initial,old⟩ := h.replay
  obtain ⟨mid,prefixPath,rest⟩ := cutJournal old (a-s.checkpoint)
  rw [disconnected,rewindToAncestor rest]
  exact ⟨initial,prefixPath,rest⟩

theorem refusedUnchanged (h : Sound s) (go : select s q bs = .attach a)
    (bad : (trial s q bs a).error = some (height,cause)) :
    follow s q bs = (.refuse height cause,s) := by
  obtain ⟨_,_,old⟩ := priorSplit h a
  have rollbackOK := rollback old q bs
  dsimp only at rollbackOK
  unfold trial at bad
  simp [follow,usingRunner,go,bad,rollbackOK]

theorem stopped (no : ∀ a, select s q bs ≠ .attach a) :
    follow s q bs = (.stop (select s q bs),s) := by
  cases choice : select s q bs <;> simp [follow,usingRunner,choice]
  exact False.elim (no _ choice)

theorem successReport (go : select s q bs = .attach a)
    (ok : (trial s q bs a).error = none) :
    follow s q bs =
      (if (displaced s a).isEmpty then .extended bs.length else .reorganised a (displaced s a) bs.length,
       publish s q bs a (trial s q bs a)) := by
  unfold trial at *
  simp [follow,usingRunner,go,ok]

-- Only selected entries need runtime snapshots. Filtering the ghost
-- journal implements the two native drains followed by connected.extend.
theorem filtered {incoming : List Connected}
    (ordered : heights incoming = List.range' (a+1) incoming.length) (floor : Nat) :
    incoming.filter (fun e => remember e.block.height floor) = incoming.drop (floor-a) := by
  induction incoming generalizing a with
  | nil => simp
  | cons head tail ih =>
    simp only [heights,List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at ordered
    rw [List.filter_cons,ih (a := a+1) ordered.2]
    by_cases later : a+1 > floor
    · simp [remember,ordered.1,later,show floor-a = 0 by omega,show floor-(a+1) = 0 by omega]
    simp only [remember,ordered.1,decide_eq_true_eq,if_neg later]
    rw [show floor-a = floor-(a+1)+1 by omega,List.drop_succ_cons]

theorem retainedIsDrop (h : Sound s) (go : select s q bs = .attach a)
    (ok : (trial s q bs a).error = none) (floor : Nat) :
    retained s a floor (trial s q bs a).entries =
      ((s.journal.take (a-s.checkpoint)) ++ (trial s q bs a).entries).drop (floor-s.checkpoint) := by
  obtain ⟨_,hit,_,_,order⟩ := attachIff.mp go
  obtain ⟨lo,_,hi,_,_⟩ := (greatest hit).1
  rw [tipHeight h] at hi
  have fresh := (runAccepted ok).2
  have ascending : heights (trial s q bs a).entries =
      List.range' (a+1) (trial s q bs a).entries.length := by
    obtain ⟨count,hs⟩ := orderedIff.mp order
    have eq : (trial s q bs a).entries.map Connected.block = bs := fresh
    have len := congrArg List.length eq
    rw [List.length_map] at len
    rw [len,count,← hs]
    have exactHeights := congrArg (List.map Block.height) eq
    rw [List.map_map] at exactHeights
    exact exactHeights
  rw [retained,filtered ascending,List.drop_append]
  have size : (s.journal.take (a-s.checkpoint)).length = a-s.checkpoint := by
    rw [List.length_take]; omega
  rw [size,show floor-s.checkpoint-(a-s.checkpoint) = floor-a by omega]
  by_cases low : floor ≤ a
  · rw [Nat.min_eq_left low]
  rw [Nat.min_eq_right (by omega)]
  rw [List.drop_eq_nil_of_le (by omega : (s.journal.take (a-s.checkpoint)).length ≤ a-s.checkpoint),
      List.drop_eq_nil_of_le (by omega : (s.journal.take (a-s.checkpoint)).length ≤ floor-s.checkpoint)]

#print axioms genesisSound
#print axioms tipHeight
#print axioms indexedHash
#print axioms checkpointAvailable
#print axioms priorSplit
#print axioms refusedUnchanged
#print axioms stopped
#print axioms successReport
#print axioms filtered
#print axioms retainedIsDrop

end Ghost.CanonicalTrees
