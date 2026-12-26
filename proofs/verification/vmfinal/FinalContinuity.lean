import FinalDirty
import FinalHistory

namespace Ghost.VMFinal

open Ghost.VMFlow (Program focus focusCons)
open Ghost.VMSiblings (Env Batch initial firstPeer storage packedCell)
open Ghost.VMStateful (clean)
open Ghost.StateFinal (Backend get getCommitted)
open Ghost.VMCalls (Cell)

def parentCell (e : Env) (gas key : Nat) : Cell :=
  (focus e.p key (initial e gas).world.slots).cell

def peerCell (e : Env) (key : Nat) : Cell :=
  (focus (storage e.target) key (firstPeer e).slots).cell

theorem cleanCell (q : Program) (k : Nat) :
    (focus q k [clean q]).cell = ⟨image q.initial k,image q.initial k⟩ := by
  rw [focusCons]
  by_cases zero : 0 = k
  · subst k; rfl
  · rw [if_neg (show (clean q).key ≠ k from zero)]
    rfl

theorem nextCells (e : Env) (gas key : Nat) :
    parentCell e gas key = ⟨image e.p.initial key,image e.p.initial key⟩ ∧
    peerCell e key = ⟨image e.target.initial key,image e.target.initial key⟩ := by
  have first : VMSiblings.Front [clean e.p] := ⟨_,[],rfl⟩
  exact ⟨(packedCell first e.p (firstPeer e).slots key).trans (cleanCell e.p key),
    cleanCell (storage e.target) key⟩

def Item.caller (p : Layout) (i : Item) :=
  parentRead (i.ctx p) (budget p i.start i.msg) i.trace
def Item.guest (p : Layout) (i : Item) := peerRead (i.ctx p) i.trace

def Item.stores (source : Backend) (p : Layout) (i : Item) (db : Accounts) :=
  let body := i.trace.transaction (i.ctx p)
  ((run source db.parent.cleared p.context.address db.parent.cells body).stores,
   (run source db.peer.cleared p.peer db.peer.cells body).stores)

-- At every transaction boundary the next VM sees clean accounting
-- cells for both owners, even if dirty or pending maps still exist.
structure Connected (source : Backend) (p : Layout) (db : Accounts) (i j : Item) : Prop where
  beginAt : j.start = i.after p
  read : ∀ read k,
    let next := i.write source p db
    get read next.parent k = i.caller p k ∧ getCommitted read next.parent k = i.caller p k ∧
    get read next.peer k = i.guest p k ∧ getCommitted read next.peer k = i.guest p k
  fresh : ∀ k, parentCell (j.ctx p) (budget p j.start j.msg) k = ⟨i.caller p k,i.caller p k⟩ ∧
    peerCell (j.ctx p) k = ⟨i.guest p k,i.guest p k⟩
  parent : ∀ row ∈ (j.stores source p (i.write source p db)).1, row.original = i.caller p row.key
  peer : ∀ row ∈ (j.stores source p (i.write source p db)).2, row.original = i.guest p row.key
  reset : let jvm := initial (j.ctx p) (budget p j.start j.msg)
          jvm.world.counter = 0 ∧ jvm.world.transient = [] ∧ jvm.world.logs = [] ∧
          (firstPeer (j.ctx p)).transient = [] ∧ (j.ctx p).p.context.firstLog = (i.after p).logs

variable {source : Backend} {p : Layout} {s : Cursor} {x : Message} {tr : Batch} {db : Accounts}
  {rows : List Item} {i j : Item}

theorem connected (state : Execution source (env p s x) (budget p s x) tr db)
    (next : j.start = proceed p s x tr) : Connected source p db ⟨s,x,tr⟩ j := by
  have live := state.live x.boundary
  constructor
  · exact next
  · exact visible state x.boundary
  · intro k
    have cells := nextCells (j.ctx p) (budget p j.start j.msg) k
    change parentCell _ _ _ = ⟨image j.start.images.parent k,image j.start.images.parent k⟩ ∧
      peerCell _ _ = ⟨image j.start.images.peer k,image j.start.images.peer k⟩ at cells
    have a : parentRead (env p s x) (budget p s x) tr = image j.start.images.parent := by
      rw [next]; exact state.written.1
    have b : peerRead (env p s x) tr = image j.start.images.peer := by
      rw [next]; exact state.written.2
    simpa only [Item.caller,Item.guest,Item.ctx,a,b] using cells
  · intro row member
    exact (live.parent.original source p.context.address _ row member).trans
      (congrFun state.written.1 row.key).symm
  · intro row member
    exact (live.peer.original source p.peer _ row member).trans
      (congrFun state.written.2 row.key).symm
  · exact ⟨rfl,rfl,rfl,rfl,congrArg Cursor.logs next⟩

theorem Follows.neighbors (steps : Follows source p s db rows)
    (earlier later : List Item) (atPair : rows = earlier ++ i :: j :: later) :
    Connected source p (storeAll source p db earlier) i j := by
  subst rows
  induction earlier generalizing s db with
  | nil =>
    cases steps with
    | next _ _ _ state rest =>
      cases rest with
      | next => exact connected state rfl
  | cons a earlier ih =>
    cases steps with
    | next _ _ _ _ rest => exact ih rest

theorem Follows.count (steps : Follows source p s db rows) :
    66996 * (s.index + rows.length) ≤ (last p s rows).used ∧
    s.index + rows.length < 2^63 := by
  have bound := steps.finished.1
  rw [← steps.totals.index]
  have room := bound.block
  have limit := bound.bounded
  exact ⟨bound.index,by have index := bound.index; omega⟩

theorem failedInputs (p : Layout) (i : Item) (failed : i.trace.tail.halt.why.success = false) :
    (i.after p).images = i.start.images := reverted (i.ctx p) i.trace failed

end Ghost.VMFinal

#print axioms Ghost.VMFinal.cleanCell
#print axioms Ghost.VMFinal.nextCells
#print axioms Ghost.VMFinal.connected
#print axioms Ghost.VMFinal.Follows.neighbors
#print axioms Ghost.VMFinal.Follows.count
#print axioms Ghost.VMFinal.failedInputs
