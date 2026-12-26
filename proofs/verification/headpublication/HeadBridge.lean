import HeadRead
import HeadPhysical
import HeadSchedule
import Publication
import Readback

namespace Ghost.HeadPublication

theorem separateStorage (k : Key) (kind : Storage.Kind) :
    ((wire k).headD 0, (wire k).length) ≠ Storage.keyShape kind := by
  cases k <;> cases kind <;> simp [wire, fixedWidth, Storage.keyShape]

theorem rootStorage (kind h : Nat) (k : Storage.Kind) :
    let key := rootPrefix ++ [kind] ++ fixed 32 h
    (key.headD 0, key.length) ≠ Storage.keyShape k := by
  cases k <;> simp [rootPrefix, Storage.keyShape]

def candidate (x : Storage.Input) (txs : List Nat) : Block :=
  ⟨⟨x.block.height, x.block.hash⟩, txs⟩

def decoded (s : Storage.Store) (decode : Nat → List Nat) : Content :=
  ⟨fun h => s ⟨.number, none, h⟩, fun h n => s ⟨.header, some n, h⟩,
   fun h n => s ⟨.body, some n, h⟩, decode⟩

theorem retainedContent (x : Storage.Input) (before after : Storage.Store)
    (ok : (Storage.writeBlockWithState x).exit = .success)
    (unique : (x.block.preimages.map Prod.fst).Nodup)
    (seen : Storage.visible before after (Storage.writeBlockWithState x))
    (decode : Nat → List Nat) :
    let d := decoded after decode
    d.number x.block.hash = some x.block.height ∧
    d.header x.block.hash x.block.height = some x.block.header ∧
    d.body x.block.hash x.block.height = some x.block.body := by
  have h := (Storage.successIff x).mp ok
  obtain ⟨ptd, parent⟩ := Option.ne_none_iff_exists'.mp h.1
  have read := Storage.retainedValue x ptd parent h.2.1 unique before after seen
  exact ⟨read ⟨⟨.number, none, x.block.hash⟩, x.block.height⟩ (by simp [Storage.exactBatch]),
    read ⟨⟨.header, some x.block.height, x.block.hash⟩, x.block.header⟩ (by simp [Storage.exactBatch]),
    read ⟨⟨.body, some x.block.height, x.block.hash⟩, x.block.body⟩ (by simp [Storage.exactBatch])⟩

inductive Event where
  | caller (a : Publication.Action)
  | writer (a : Action)
  deriving DecidableEq

-- Refine the first head call of the publication trace. The direct case
-- below has exactly one such call. A fatal exit has no caller suffix.
def expand (r : Result) : List Publication.Action → List Event
  | [] => []
  | .writeHead id :: rest =>
    .caller (.writeHead id) :: (r.actions.map Event.writer ++
      if r.exit = .returned then rest.map Event.caller else [])
  | a :: rest => .caller a :: expand r rest

def direct (p : Publication.Input) :=
  (Publication.writeBlockAndSetHead p).status = .canonical ∧ p.parent = p.current

def entering (p : Publication.Input) :=
  (Publication.started p ++ [Publication.Action.mark .canonical, .writeHead p.block]).map Event.caller

def leaving (p : Publication.Input) :=
  (Publication.Action.evict p.hash ::
    (Publication.canonicalMessages p).map Publication.Action.send).map Event.caller

theorem directTrace (p : Publication.Input) (ok : direct p) (r : Result) :
    expand r (Publication.writeBlockAndSetHead p).actions =
    entering p ++ r.actions.map Event.writer ++ (if r.exit = .returned then leaving p else []) := by
  rw [Publication.canonicalOrder p ((Publication.canonicalIff p).mp ok.1)]
  simp [Publication.started, Publication.switchActions, ok.2, entering, leaving, expand]

theorem noTail (p : Publication.Input) (ok : direct p) (b : Block) (c : Calls)
    (failed : ¬accepted b c) :
    expand (writeHeadBlock b c) (Publication.writeBlockAndSetHead p).actions =
      entering p ++ (writeHeadBlock b c).actions.map Event.writer := by
  simp [directTrace p ok, returnsIff, failed]

theorem ordinaryOrder (p : Publication.Input) (ok : direct p) (b : Block) (c : Calls)
    (done : accepted b c) :
    expand (writeHeadBlock b c) (Publication.writeBlockAndSetHead p).actions =
      entering p ++ (prepare b c.index ++ [Action.submit, .ack] ++ update b.head c.history).map Event.writer ++
      leaving p := by
  simp [directTrace p ok, acknowledgedOrder b c done, update]

-- The storage and publication inputs describe the same candidate. Header and
-- body labels denote decoded data. Visibility is needed for both batches.
theorem publishedReadback (p : Publication.Input) (x : Storage.Input)
    (ok : direct p) (hash : p.hash = x.block.hash)
    (stored : p.writeError = none → (Storage.writeBlockWithState x).exit = .success)
    (unique : (x.block.preimages.map Prod.fst).Nodup)
    (before after : Storage.Store) (reads : Storage.visible before after (Storage.writeBlockWithState x))
    (decode : Nat → List Nat) (txs : List Nat) (v : Valid (candidate x txs)) (nonzero : p.hash ≠ 0)
    (s next : Disk) (ops : List Edit) (m : Memory) (c : Calls) (done : accepted (candidate x txs) c)
    (order : markers ops = pending (candidate x txs) c.index)
    (observed : VisibleBytes s next ops) :
    let d := decoded after decode
    let cache := applyActions m (writeHeadBlock (candidate x txs) c).actions
    readHeadHeader (view next) d = some x.block.header ∧
    readHeadBlock (view next) d = some (x.block.header, x.block.body) ∧
    currentBlock cache = ⟨x.block.height, p.hash⟩ ∧
    readBlockHash (view next) = (currentBlock cache).hash := by
  have seen := physicalVisibility s next ops (candidate x txs) c.index v order observed
  have w := ((Publication.canonicalIff p).mp ok.1).1.1
  obtain ⟨n, hh, body⟩ := retainedContent x before after (stored w) unique reads decode
  have positive : (candidate x txs).head.hash ≠ 0 := by simpa only [hash, candidate] using nonzero
  obtain ⟨a, h⟩ := headRead (view s) (view next) (candidate x txs) c.index seen v positive
    (decoded after decode) x.block.header x.block.body n hh body
  have read := (readMarkers (view s) (view next) (candidate x txs) c.index seen v).2.2
  dsimp only
  rw [published _ c m done, hash]
  exact ⟨a, h, rfl, read⟩

#print axioms separateStorage
#print axioms rootStorage
#print axioms retainedContent
#print axioms directTrace
#print axioms noTail
#print axioms ordinaryOrder
#print axioms publishedReadback

end Ghost.HeadPublication
