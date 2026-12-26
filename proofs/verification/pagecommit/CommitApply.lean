import CommitTrace

namespace Ghost.PageCommit
open Ghost.SnapshotPages

-- Input at the page branch after validating a record, adding the pending
-- slot and staging the leaf and index changes. The kind and tree index fix
-- the scope of both the pending map and the database observations.
structure Entry where
  kind : Nat
  tree : Nat
  last : Nat
  source : LeafSource
  pending : Pending
  disk : Bool
  openError : Option Nat

def Entry.valid (r : Entry) := validTree r.kind

structure RootWrite where
  kind : Nat
  tree : Nat
  page : Nat
  root : Bytes
  deriving DecidableEq

abbrev Root := Nat → List Bytes → Bytes
abbrev Reader := Entry → LeafResult

def original (r : Entry) := lookupLoop r.source r.pending (pageSlots r.last)

def ordered (r : Entry) :=
  readPage r.source r.pending r.disk r.openError (pageSlots r.last)

def branch (root : Root) (read : Reader) (r : Entry) : Except LeafError (Option RootWrite) :=
  if closes r.valid r.last then
    match (read r).result with
    | .error e => .error e
    | .ok notes => .ok (some ⟨r.kind,r.tree,pageNumber r.last,root r.kind (notes.map Note.leaf)⟩)
  else .ok none

def Agrees (r : Entry) :=
  closes r.valid r.last = true →
  startScan (scanCount r.pending (pageSlots r.last)) r.disk = true →
    r.openError = none ∧
    Consistent r.source ((pageSlots r.last).take (scanCount r.pending (pageSlots r.last)))

theorem bypass (root : Root) (read : Reader) (r : Entry)
    (partialOrMarker : r.valid = false ∨ r.last % 4096 ≠ 4095) :
    branch root read r = .ok none := by
  unfold branch
  split
  · rename_i h
    rw [pageBoundary] at h
    rcases partialOrMarker with h₁ | h₁
    · simp [h₁] at h
    · exact False.elim (h₁ h.2)
  · rfl

theorem noRootAfterFailure (root : Root) (r : Entry) (e : LeafError)
    (full : closes r.valid r.last) (bad : (ordered r).result = .error e) :
    branch root ordered r = .error e := by
  simp [branch,full,bad]

theorem sameBranch (root : Root) (r : Entry) (ok : Agrees r) :
    branch root ordered r = branch root original r := by
  unfold branch
  by_cases full : closes r.valid r.last = true
  · have eq : (ordered r).result = (original r).result := by
      unfold ordered original
      by_cases run : startScan (scanCount r.pending (pageSlots r.last)) r.disk = true
      · obtain ⟨opened,consistent⟩ := ok full run
        rw [opened]
        exact sameRead _ _ _ _ consistent
      · have skip : scanCount r.pending (pageSlots r.last) < 8 ∨ r.disk = false := by
          rw [eligible,scanRoute] at run
          by_cases h : r.disk = false
          · exact Or.inr h
          · have yes : r.disk = true := by simpa using h
            exact Or.inl (Nat.lt_of_not_ge (fun long => run ⟨long,yes⟩))
        rw [pointOnly _ _ _ _ _ skip]
    rw [if_pos full, if_pos full,eq]
  · simp [full]

theorem expectedRoot (root : Root) (r : Entry) (row : Nat → Note) (pre post : List Nat)
    (full : closes r.valid r.last) (slots : pageSlots r.last = pre ++ post)
    (disk : r.disk = true) (opened : r.openError = none)
    (free : Free r.pending pre) (pending : InBlock r.pending row post)
    (loaded : OnDisk r.source row pre) (long : 8 ≤ pre.length) :
    branch root ordered r = .ok (some ⟨r.kind,r.tree,pageNumber r.last,
      root r.kind ((pageSlots r.last).map (fun i => (row i).leaf))⟩) := by
  unfold branch ordered
  rw [if_pos full,slots,disk,opened,densePage _ _ _ _ _ free pending loaded long]
  simp [List.map_map,Function.comp_def]

-- The unaltered parts of applyBlock may reject an entry before its page
-- branch, fail to stage a root or fail to stage the final block entry.
-- Parameterize them by the current batch, including its ordered writes.
inductive BatchError where
  | existing (code : Nat)
  | page (cause : LeafError)
  deriving DecidableEq

structure Writer (α : Type) where
  prior : α → Entry → Except BatchError α
  put : α → RootWrite → Except BatchError α
  block : α → Except BatchError α

def stage {α : Type} (w : Writer α) (root : Root) (read : Reader) (batch : α) (r : Entry) :
    Except BatchError α := do
  let next ← w.prior batch r
  match branch root read r with
  | .error e => throw (.page e)
  | .ok none => return next
  | .ok (some entry) => w.put next entry

def stageBlock {α : Type} (w : Writer α) (root : Root) (read : Reader) :
    List Entry → α → Except BatchError α
  | [], batch => w.block batch
  | r::rs, batch => do
    let next ← stage w root read batch r
    stageBlock w root read rs next

theorem stageExact {α : Type} (w : Writer α) (root : Root) (batch : α)
    (r : Entry) (ok : Agrees r) :
    stage w root ordered batch r = stage w root original batch r := by
  unfold stage
  rw [sameBranch root r ok]

theorem sameBlock {α : Type} (w : Writer α) (root : Root) (batch : α)
    (records : List Entry) (ok : ∀ r ∈ records, Agrees r) :
    stageBlock w root ordered records batch = stageBlock w root original records batch := by
  induction records generalizing batch with
  | nil => rfl
  | cons r rs ih =>
    rw [stageBlock,stageBlock,stageExact _ _ _ _ (ok r (by simp))]
    cases stage w root original batch r with
    | error e => rfl
    | ok next => exact ih next (fun k h => ok k (by simp [h]))

theorem stopBeforePublication {α : Type} (w : Writer α) (root : Root) (batch staged : α)
    (r : Entry) (rs : List Entry) (e : LeafError)
    (ready : w.prior batch r = .ok staged) (full : closes r.valid r.last)
    (bad : (ordered r).result = .error e) :
    stageBlock w root ordered (r::rs) batch = .error (.page e) := by
  rw [stageBlock,stage,ready,noRootAfterFailure root r e full bad]
  rfl

-- ApplyBlock and Sync have different publication and error handling.
-- A caller observing the staged result sees the same outcome.
theorem samePublication {α β : Type} (w : Writer α) (root : Root) (batch : α)
    (records : List Entry) (ok : ∀ r ∈ records, Agrees r)
    (observe : Except BatchError α → β) :
    observe (stageBlock w root ordered records batch) =
      observe (stageBlock w root original records batch) := by
  rw [sameBlock _ _ _ _ ok]

#print axioms bypass
#print axioms noRootAfterFailure
#print axioms sameBranch
#print axioms expectedRoot
#print axioms stageExact
#print axioms sameBlock
#print axioms stopBeforePublication
#print axioms samePublication

end Ghost.PageCommit
