import PirLayout

namespace Ghost.PIRProtocol

-- Anchor arithmetic from snapshot.go (SnapshotNumber).
def snapshotNumber (head : Nat) : Nat :=
  head - head % snapshotInterval

theorem snapshotNumberBounds (head : Nat) :
    snapshotNumber head ≤ head ∧
    head - snapshotNumber head < snapshotInterval ∧
    snapshotNumber head % snapshotInterval = 0 := by
  unfold snapshotNumber snapshotInterval
  omega

theorem snapshotNumberMaxMultiple (head m : Nat)
    (hle : m ≤ head) (hdiv : m % snapshotInterval = 0) :
    m ≤ snapshotNumber head := by
  unfold snapshotNumber snapshotInterval at *
  omega

-- Modular ring coefficient helpers from ring.go (addMod, subMod, signedMod).
def addMod (a b : Nat) : Nat :=
  if a + b ≥ modulusQ then a + b - modulusQ else a + b

def subMod (a b : Nat) : Nat :=
  if a ≥ b then a - b else a + modulusQ - b

def signedMod (v : Int) : Nat :=
  if v < 0 then modulusQ - v.natAbs else v.toNat

theorem addModRange (a b : Nat) (ha : a < modulusQ) (hb : b < modulusQ) :
    addMod a b < modulusQ := by
  unfold addMod modulusQ at *
  split <;> omega

theorem subModRange (a b : Nat) (ha : a < modulusQ) (hb : b < modulusQ) :
    subMod a b < modulusQ := by
  unfold subMod modulusQ at *
  split <;> omega

theorem signedModRange (v : Int) (hlo : -(errorEta : Int) ≤ v) (hhi : v ≤ errorEta) :
    signedMod v < modulusQ := by
  unfold signedMod errorEta modulusQ at *
  split <;> omega

-- Snapshot retention ring and two-phase build/commit lifecycle.
-- In core/ghostpir, Snapshotter and BulkServer retain a single active atomic
-- snapshot slot (capacity 1). We prove the bounded retention-ring invariants
-- for arbitrary capacity cap, then specialize to snapshotterSlots = 1.
structure SnapshotMeta where
  id : Nat
  anchorHash : Nat
  anchorHeight : Nat
  entries : Nat
  deriving DecidableEq

def SnapshotMeta.valid (m : SnapshotMeta) : Prop :=
  m.anchorHeight % snapshotInterval = 0

structure PendingBuild where
  id : Nat
  anchorHash : Nat
  anchorHeight : Nat
  rootsVerified : Bool
  dbsPreprocessed : Bool
  deriving DecidableEq

def PendingBuild.ready (p : PendingBuild) : Bool :=
  decide (p.anchorHeight % snapshotInterval = 0) && p.rootsVerified && p.dbsPreprocessed

structure RingState where
  committed : List SnapshotMeta
  staged : Option PendingBuild
  rebuilds : Nat
  deriving DecidableEq

def RingState.empty : RingState := ⟨[], none, 0⟩

def insertCommitted (cap : Nat) (m : SnapshotMeta) (xs : List SnapshotMeta) : List SnapshotMeta :=
  (m :: xs.filter (fun s => decide (s.id ≠ m.id ∧ s.anchorHeight ≠ m.anchorHeight))).take cap

def lookupById (st : RingState) (id : Nat) : Option SnapshotMeta :=
  st.committed.find? (fun s => s.id == id)

def lookupByHeight (st : RingState) (h : Nat) : Option SnapshotMeta :=
  st.committed.find? (fun s => s.anchorHeight == h)

inductive RingEvent where
  | beginBuild (p : PendingBuild)
  | commitStaged (entries : Nat)
  | abortStaged
  | serveId (id : Nat)
  | serveHeight (h : Nat)
  | evictOldest
  | evictNonCanonical (isCanonical : Nat → Bool)
  | evictAll
  | restart

def ringStep (cap : Nat) (st : RingState) : RingEvent → RingState
  | .beginBuild p => { st with staged := some p }
  | .commitStaged entries =>
      match st.staged with
      | some p =>
          if p.ready then
            let snap : SnapshotMeta := ⟨p.id, p.anchorHash, p.anchorHeight, entries⟩
            { committed := insertCommitted cap snap st.committed
              staged := none
              rebuilds := st.rebuilds + 1 }
          else
            { st with staged := none }
      | none => st
  | .abortStaged => { st with staged := none }
  | .serveId _ => st
  | .serveHeight _ => st
  | .evictOldest => { st with committed := st.committed.dropLast }
  | .evictNonCanonical isCanonical =>
      { st with committed := st.committed.filter (fun s => isCanonical s.anchorHash) }
  | .evictAll => { st with committed := [], staged := none }
  | .restart => { committed := st.committed.take cap, staged := none, rebuilds := st.rebuilds }

def runRing (cap : Nat) (init : RingState) (events : List RingEvent) : RingState :=
  events.foldl (ringStep cap) init

def RingInv (cap : Nat) (st : RingState) : Prop :=
  st.committed.length ≤ cap ∧
  (st.committed.map SnapshotMeta.id).Nodup ∧
  (st.committed.map SnapshotMeta.anchorHeight).Nodup ∧
  ∀ s ∈ st.committed, s.valid

private theorem nodup_map_take {α β : Type} (f : α → β) (n : Nat) {xs : List α}
    (h : (xs.map f).Nodup) : ((xs.take n).map f).Nodup := by
  rw [List.map_take]
  exact h.sublist (List.take_sublist n (xs.map f))

private theorem nodup_map_filter {α β : Type} (f : α → β) (p : α → Bool) {xs : List α}
    (h : (xs.map f).Nodup) : ((xs.filter p).map f).Nodup := by
  exact h.sublist ((List.filter_sublist).map f)

private theorem nodup_map_dropLast {α β : Type} (f : α → β) {xs : List α}
    (h : (xs.map f).Nodup) : (xs.dropLast.map f).Nodup := by
  exact h.sublist ((List.dropLast_sublist xs).map f)

private theorem insertCommitted_length (cap : Nat) (m : SnapshotMeta) (xs : List SnapshotMeta) :
    (insertCommitted cap m xs).length ≤ cap := by
  unfold insertCommitted
  rw [List.length_take]
  exact Nat.min_le_left _ _

private theorem insertCommitted_nodup_id (cap : Nat) (m : SnapshotMeta) {xs : List SnapshotMeta}
    (h : (xs.map SnapshotMeta.id).Nodup) :
    ((insertCommitted cap m xs).map SnapshotMeta.id).Nodup := by
  unfold insertCommitted
  apply nodup_map_take
  rw [List.map_cons, List.nodup_cons]
  constructor
  · intro hmem
    obtain ⟨s, hs, hid⟩ := List.mem_map.mp hmem
    have hf := (List.mem_filter.mp hs).2
    simp only [decide_eq_true_eq] at hf
    exact hf.1 hid
  · exact nodup_map_filter _ _ h

private theorem insertCommitted_nodup_height (cap : Nat) (m : SnapshotMeta) {xs : List SnapshotMeta}
    (h : (xs.map SnapshotMeta.anchorHeight).Nodup) :
    ((insertCommitted cap m xs).map SnapshotMeta.anchorHeight).Nodup := by
  unfold insertCommitted
  apply nodup_map_take
  rw [List.map_cons, List.nodup_cons]
  constructor
  · intro hmem
    obtain ⟨s, hs, hh⟩ := List.mem_map.mp hmem
    have hf := (List.mem_filter.mp hs).2
    simp only [decide_eq_true_eq] at hf
    exact hf.2 hh
  · exact nodup_map_filter _ _ h

private theorem insertCommitted_valid (cap : Nat) (m : SnapshotMeta) {xs : List SnapshotMeta}
    (hm : m.valid) (hxs : ∀ s ∈ xs, s.valid) :
    ∀ s ∈ insertCommitted cap m xs, s.valid := by
  intro s hs
  have hmem := List.mem_of_mem_take hs
  cases List.mem_cons.mp hmem with
  | inl heq => rw [heq]; exact hm
  | inr htail => exact hxs s (List.mem_filter.mp htail).1

private theorem ready_implies_valid (p : PendingBuild) (h : p.ready = true) :
    p.anchorHeight % snapshotInterval = 0 := by
  unfold PendingBuild.ready at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem ringStepPreservesInv (cap : Nat) (st : RingState) (ev : RingEvent)
    (h : RingInv cap st) : RingInv cap (ringStep cap st ev) := by
  rcases h with ⟨hlen, hid, hht, hval⟩
  cases ev with
  | beginBuild p => exact ⟨hlen, hid, hht, hval⟩
  | abortStaged => exact ⟨hlen, hid, hht, hval⟩
  | serveId _ => exact ⟨hlen, hid, hht, hval⟩
  | serveHeight _ => exact ⟨hlen, hid, hht, hval⟩
  | evictOldest =>
      refine ⟨Nat.le_trans (List.dropLast_sublist _).length_le hlen,
              nodup_map_dropLast _ hid,
              nodup_map_dropLast _ hht,
              fun s hs => hval s ((List.dropLast_sublist _).subset hs)⟩
  | evictNonCanonical isCan =>
      refine ⟨Nat.le_trans (List.length_filter_le _ _) hlen,
              nodup_map_filter _ _ hid,
              nodup_map_filter _ _ hht,
              fun s hs => hval s (List.mem_filter.mp hs).1⟩
  | evictAll =>
      refine ⟨Nat.zero_le _, List.nodup_nil, List.nodup_nil, ?_⟩
      intro s hs; cases hs
  | restart =>
      dsimp only [ringStep]
      refine ⟨by rw [List.length_take]; exact Nat.min_le_left _ _,
              nodup_map_take _ _ hid,
              nodup_map_take _ _ hht,
              fun s hs => hval s (List.mem_of_mem_take hs)⟩
  | commitStaged entries =>
      dsimp only [ringStep]
      cases hst : st.staged with
      | none => exact ⟨hlen, hid, hht, hval⟩
      | some p =>
          dsimp only
          cases hr : p.ready with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨hlen, hid, hht, hval⟩
          | true =>
              simp only [↓reduceIte]
              refine ⟨insertCommitted_length _ _ _,
                      insertCommitted_nodup_id _ _ hid,
                      insertCommitted_nodup_height _ _ hht,
                      insertCommitted_valid _ _ (ready_implies_valid p hr) hval⟩

theorem ringRunPreservesInv (cap : Nat) (init : RingState) (events : List RingEvent)
    (h : RingInv cap init) : RingInv cap (runRing cap init events) := by
  induction events generalizing init with
  | nil => exact h
  | cons ev rest ih =>
      rw [runRing, List.foldl_cons]
      exact ih (ringStep cap init ev) (ringStepPreservesInv cap init ev h)

theorem emptyRingInv (cap : Nat) : RingInv cap RingState.empty := by
  refine ⟨Nat.zero_le _, List.nodup_nil, List.nodup_nil, ?_⟩
  intro s hs; cases hs

theorem ringCapBound (cap : Nat) (events : List RingEvent) :
    (runRing cap RingState.empty events).committed.length ≤ cap :=
  (ringRunPreservesInv cap RingState.empty events (emptyRingInv cap)).1

theorem singleSlotCap (events : List RingEvent) :
    (runRing snapshotterSlots RingState.empty events).committed.length ≤ 1 :=
  ringCapBound snapshotterSlots events

private theorem unique_of_nodup_map {α β : Type} (f : α → β) {xs : List α}
    (hn : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (heq : f a = f b) :
    a = b := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
      rw [List.map_cons, List.nodup_cons] at hn
      cases List.mem_cons.mp ha with
      | inl hax =>
          cases List.mem_cons.mp hb with
          | inl hbx => rw [hax, hbx]
          | inr hbr =>
              exfalso
              apply hn.1
              rw [← hax, heq]
              exact List.mem_map_of_mem hbr
      | inr har =>
          cases List.mem_cons.mp hb with
          | inl hbx =>
              exfalso
              apply hn.1
              rw [← hbx, ← heq]
              exact List.mem_map_of_mem har
          | inr hbr => exact ih hn.2 har hbr

theorem lookupByIdUnique (cap : Nat) (st : RingState) (id : Nat) (s : SnapshotMeta)
    (hinv : RingInv cap st) (hfind : lookupById st id = some s) :
    s ∈ st.committed ∧ s.id = id ∧ s.valid ∧
    ∀ s' ∈ st.committed, s'.id = id → s' = s := by
  unfold lookupById at hfind
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  have hid : s.id = id := beq_iff_eq.mp hpred
  refine ⟨hmem, hid, hinv.2.2.2 s hmem, ?_⟩
  intro s' hs' hid'
  exact unique_of_nodup_map SnapshotMeta.id hinv.2.1 hs' hmem (hid'.trans hid.symm)

theorem lookupByIdComplete (cap : Nat) (st : RingState) (s : SnapshotMeta)
    (hinv : RingInv cap st) (hmem : s ∈ st.committed) :
    lookupById st s.id = some s := by
  cases hfind : lookupById st s.id with
  | none =>
      have hfalse := List.find?_eq_none.mp hfind s hmem
      simp at hfalse
  | some s' =>
      have huniq := (lookupByIdUnique cap st s.id s' hinv hfind).2.2.2 s hmem rfl
      rw [huniq]

theorem lookupByIdMiss (st : RingState) (id : Nat)
    (habsent : ∀ s ∈ st.committed, s.id ≠ id) :
    lookupById st id = none := by
  unfold lookupById
  rw [List.find?_eq_none]
  intro s hs
  simp [habsent s hs]

theorem lookupByHeightUnique (cap : Nat) (st : RingState) (h : Nat) (s : SnapshotMeta)
    (hinv : RingInv cap st) (hfind : lookupByHeight st h = some s) :
    s ∈ st.committed ∧ s.anchorHeight = h ∧ s.valid ∧
    ∀ s' ∈ st.committed, s'.anchorHeight = h → s' = s := by
  unfold lookupByHeight at hfind
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  have hht : s.anchorHeight = h := beq_iff_eq.mp hpred
  refine ⟨hmem, hht, hinv.2.2.2 s hmem, ?_⟩
  intro s' hs' hht'
  exact unique_of_nodup_map SnapshotMeta.anchorHeight hinv.2.2.1 hs' hmem (hht'.trans hht.symm)

theorem stagedNotServed (st : RingState) (p : PendingBuild)
    (_hstaged : st.staged = some p) (hfresh : ∀ s ∈ st.committed, s.id ≠ p.id) :
    lookupById st p.id = none :=
  lookupByIdMiss st p.id hfresh

theorem unreadyCommitDiscarded (cap : Nat) (st : RingState) (p : PendingBuild) (entries : Nat)
    (hstaged : st.staged = some p) (hunready : p.ready = false) :
    (ringStep cap st (.commitStaged entries)).committed = st.committed ∧
    (ringStep cap st (.commitStaged entries)).staged = none := by
  simp [ringStep, hstaged, hunready]

theorem singleSlotEvictsOld (st : RingState) (p : PendingBuild) (entries : Nat)
    (old : SnapshotMeta) (hcur : st.committed = [old]) (hstaged : st.staged = some p)
    (hready : p.ready = true) (hdiff : p.id ≠ old.id) :
    let next := ringStep snapshotterSlots st (.commitStaged entries)
    lookupById next old.id = none ∧
    lookupById next p.id = some ⟨p.id, p.anchorHash, p.anchorHeight, entries⟩ := by
  have hne : (p.id == old.id) = false := beq_false_of_ne hdiff
  simp [ringStep, insertCommitted, snapshotterSlots, lookupById, hcur, hstaged, hready, hne]

theorem restartPreservesCommittedDiscardsStaged (cap : Nat) (st : RingState)
    (hinv : RingInv cap st) :
    let st' := ringStep cap st .restart
    st'.committed = st.committed ∧ st'.staged = none ∧ RingInv cap st' := by
  refine ⟨List.take_of_length_le hinv.1, rfl, ringStepPreservesInv cap st .restart hinv⟩

-- BulkServer update and restart recovery state machine (bulk.go + restart_test.go).
structure BulkSnap where
  id : Nat
  anchorHash : Nat
  anchorHeight : Nat
  headHeight : Nat
  deriving DecidableEq

structure BulkServerState where
  cur : Option BulkSnap
  waiting : Option Nat
  staged : Option PendingBuild
  deriving DecidableEq

def BulkServerState.empty : BulkServerState := ⟨none, none, none⟩

inductive BulkEvent where
  | stageBuild (p : PendingBuild)
  | updateOk (id anchorHash headHeight : Nat)
  | updateUnavailable (anchorHash : Nat)
  | updateFailed
  | restartKept
  | restartPruned (anchorHash : Nat)

def bulkStep (st : BulkServerState) : BulkEvent → BulkServerState
  | .stageBuild p => { st with staged := some p }
  | .updateOk id anchorHash headHeight =>
      if st.waiting == some anchorHash then
        { cur := none, waiting := st.waiting, staged := none }
      else
        { cur := some ⟨id, anchorHash, snapshotNumber headHeight, headHeight⟩
          waiting := none
          staged := none }
  | .updateUnavailable anchorHash =>
      { cur := none, waiting := some anchorHash, staged := none }
  | .updateFailed =>
      { cur := none, waiting := none, staged := none }
  | .restartKept =>
      { cur := st.cur, waiting := none, staged := none }
  | .restartPruned anchorHash =>
      { cur := none, waiting := some anchorHash, staged := none }

def runBulk (init : BulkServerState) (events : List BulkEvent) : BulkServerState :=
  events.foldl bulkStep init

def BulkInv (st : BulkServerState) : Prop :=
  ∀ b, st.cur = some b →
    b.anchorHeight = snapshotNumber b.headHeight ∧
    b.anchorHeight % snapshotInterval = 0 ∧
    b.headHeight - b.anchorHeight < snapshotInterval

theorem bulkStepPreservesInv (st : BulkServerState) (ev : BulkEvent) (h : BulkInv st) :
    BulkInv (bulkStep st ev) := by
  cases ev with
  | stageBuild p => exact h
  | updateOk id anchorHash headHeight =>
      intro b hb
      dsimp only [bulkStep] at hb
      split at hb
      · cases hb
      · injection hb with heq
        subst heq
        have hbnd := snapshotNumberBounds headHeight
        exact ⟨rfl, hbnd.2.2, hbnd.2.1⟩
  | updateUnavailable _ => intro b hb; cases hb
  | updateFailed => intro b hb; cases hb
  | restartKept => exact h
  | restartPruned _ => intro b hb; cases hb

theorem bulkRunPreservesInv (events : List BulkEvent) :
    BulkInv (runBulk BulkServerState.empty events) := by
  have hinit : BulkInv BulkServerState.empty := by intro b hb; cases hb
  suffices ∀ init, BulkInv init → BulkInv (runBulk init events) from this _ hinit
  induction events with
  | nil => intro init h; exact h
  | cons ev rest ih =>
      intro init h
      rw [runBulk, List.foldl_cons]
      exact ih (bulkStep init ev) (bulkStepPreservesInv init ev h)

theorem bulkPrunedRestartNoStale (st : BulkServerState) (anchorHash id headHeight : Nat) :
    let afterRestart := bulkStep st (.restartPruned anchorHash)
    afterRestart.cur = none ∧
    afterRestart.staged = none ∧
    (bulkStep afterRestart (.updateOk id anchorHash headHeight)).cur = none := by
  simp [bulkStep]

theorem bulkNextAnchorRecovers (st : BulkServerState) (oldAnchor newAnchor id headHeight : Nat)
    (hdiff : oldAnchor ≠ newAnchor) :
    let afterWait := bulkStep st (.restartPruned oldAnchor)
    let recovered := bulkStep afterWait (.updateOk id newAnchor headHeight)
    recovered.waiting = none ∧
    recovered.staged = none ∧
    recovered.cur = some ⟨id, newAnchor, snapshotNumber headHeight, headHeight⟩ := by
  have hne : (some oldAnchor == some newAnchor) = false := by
    simp [beq_eq_false_iff_ne, hdiff]
  simp [bulkStep, hne]

end Ghost.PIRProtocol

#print axioms Ghost.PIRProtocol.snapshotNumberBounds
#print axioms Ghost.PIRProtocol.snapshotNumberMaxMultiple
#print axioms Ghost.PIRProtocol.addModRange
#print axioms Ghost.PIRProtocol.subModRange
#print axioms Ghost.PIRProtocol.signedModRange
#print axioms Ghost.PIRProtocol.ringStepPreservesInv
#print axioms Ghost.PIRProtocol.ringRunPreservesInv
#print axioms Ghost.PIRProtocol.ringCapBound
#print axioms Ghost.PIRProtocol.singleSlotCap
#print axioms Ghost.PIRProtocol.lookupByIdUnique
#print axioms Ghost.PIRProtocol.lookupByIdComplete
#print axioms Ghost.PIRProtocol.lookupByIdMiss
#print axioms Ghost.PIRProtocol.lookupByHeightUnique
#print axioms Ghost.PIRProtocol.stagedNotServed
#print axioms Ghost.PIRProtocol.unreadyCommitDiscarded
#print axioms Ghost.PIRProtocol.singleSlotEvictsOld
#print axioms Ghost.PIRProtocol.restartPreservesCommittedDiscardsStaged
#print axioms Ghost.PIRProtocol.bulkStepPreservesInv
#print axioms Ghost.PIRProtocol.bulkRunPreservesInv
#print axioms Ghost.PIRProtocol.bulkPrunedRestartNoStale
#print axioms Ghost.PIRProtocol.bulkNextAnchorRecovers
