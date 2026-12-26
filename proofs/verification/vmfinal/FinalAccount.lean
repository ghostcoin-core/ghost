import FinalJournal

namespace Ghost.VMFinal

open Ghost.StateFinal
open Ghost.VMCalls (Work)

-- Existing nonempty accounts, with no balance changes, destruction or
-- out-of-band dirties. Storage journal entries alone select Finalise.
def finishAccount (source : Backend) (owner : Nat) (a : Account) (work : Work) :=
  let result := run source a.cleared owner a.cells work
  let tx : Tx := {writes := writes owner work,clearEmpty := true}
  nodeFinish a tx (!result.entries.isEmpty) result.cells

inductive Boundary where
  | next
  | root
  | commit
  deriving DecidableEq, Repr

def close (a : Account) : Boundary → Account
  | .next => a
  | .root => nodeRoot a
  | .commit => nodeCommit a

-- The interpreter uses a first-match list for the transaction baseline.
-- The storage layer uses a key-indexed map updated in chronological order.
def image (entries : Writes) (k : Nat) := VMFlow.lookup k entries

def update (owner : Nat) (before : Writes) (body : Work) :=
  (writes owner body).reverse ++ before

theorem imageHead (entries : Writes) (k v : Nat) :
    image ((k,v) :: entries) = put (image entries) k v := by
  funext i
  by_cases same : i = k
  · simp [image,VMFlow.lookup,same,put]
  · simp [image,VMFlow.lookup,same,List.lookup_cons,beq_eq_false_iff_ne.mpr same,put]

theorem imagePatch (xs entries : Writes) :
    image (xs.reverse ++ entries) = patch (image entries) xs := by
  induction xs generalizing entries with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih,imageHead]
    rfl

structure Opened (a : Account) (xs : Writes) : Prop where
  well : Well a
  live : a.live
  values : book a.cells = image xs

variable {a : Account} {xs : Writes}

theorem openImage (xs : Writes) : Opened (fresh true (image xs)) xs :=
  ⟨freshWell _ _,rfl,rfl⟩

theorem Opened.equal {b : Account} (h : Opened a xs) (ready : Well b) (same : view b = view a) :
    Opened b xs :=
  ⟨ready,(congrArg View.live same).trans h.live,(congrArg View.values same).trans h.values⟩

theorem Opened.boundary (h : Opened a xs) (atEnd : Boundary) : Opened (close a atEnd) xs := by
  cases atEnd with
  | next => exact h
  | root => exact h.equal (root h.well).well (root h.well).same
  | commit => exact h.equal (commit h.well).1 (commit h.well).2

theorem Opened.getters (h : Opened a xs) (source : Backend) (k : Key) :
    get source a k = image xs k ∧ getCommitted source a k = image xs k ∧
    ((nodeRoot a).cells k).trie = image xs k ∧
    get source (nodeCommit a) k = image xs k ∧ getCommitted source (nodeCommit a) k = image xs k := by
  rw [← h.values]
  exact everyRead source source h.well [] k

theorem Opened.updates (h : Opened a xs) (source : Backend) (owner : Nat) (body : Work) :
    Opened (finishAccount source owner a body) (update owner xs body) := by
  let tx : Tx := {writes := writes owner body,clearEmpty := true}
  have result := finish h.well tx false (by simp [h.live])
    (replay source h.well.good owner body).ready
  have same : view (finishAccount source owner a body) = ⟨true,image (update owner xs body)⟩ := by
    have right : image (update owner xs body) = patch (book a.cells) (writes owner body) := by
      rw [update,imagePatch,h.values]
    simpa only [tx,complete,finishAccount,view,h.live,Bool.false_or,Bool.and_false,
      Bool.false_eq_true,↓reduceIte,right] using result.2
  exact ⟨result.1,congrArg View.live same,congrArg View.values same⟩

theorem Opened.written (h : Opened a xs) (source : Backend) (owner : Nat) (body : Work) :
    book (run source a.cleared owner a.cells body).cells = image (update owner xs body) := by
  rw [update,imagePatch,(replay source h.well.good owner body).ready.value,h.values]

theorem Opened.original (h : Opened a xs) (source : Backend) (owner : Nat) (body : Work) :
    ∀ row ∈ (run source a.cleared owner a.cells body).stores, row.original = image xs row.key := by
  intro row member
  exact ((originalRead source source h.well h.live owner body).1 row member).trans
    (h.getters source row.key).2.1

end Ghost.VMFinal

#print axioms Ghost.VMFinal.imageHead
#print axioms Ghost.VMFinal.imagePatch
#print axioms Ghost.VMFinal.openImage
#print axioms Ghost.VMFinal.Opened.equal
#print axioms Ghost.VMFinal.Opened.boundary
#print axioms Ghost.VMFinal.Opened.getters
#print axioms Ghost.VMFinal.Opened.updates
#print axioms Ghost.VMFinal.Opened.written
#print axioms Ghost.VMFinal.Opened.original
