-- Generated from the typed storage operations by project.go.
import StorageTypes

namespace Ghost.Storage

def window : Nat := 128
def imageLimit : Nat := 4194304
def idealBatch : Nat := 102400

-- First byte and total encoded key length.
def keyShape : Kind → Nat × Nat
  | .td => (104, 42)
  | .body => (98, 41)
  | .number => (72, 33)
  | .header => (104, 41)
  | .receipts => (114, 41)
  | .preimage => (115, 43)

def blockBatch (b : Block) (ptd : Nat) : List Entry :=
  [⟨⟨.td, some b.height, b.hash⟩, b.difficulty + ptd⟩] ++
  [⟨⟨.body, some b.height, b.hash⟩, b.body⟩,
   ⟨⟨.number, none, b.hash⟩, b.height⟩,
   ⟨⟨.header, some b.height, b.hash⟩, b.header⟩] ++
  [⟨⟨.receipts, some b.height, b.hash⟩, b.receipts⟩] ++
  b.preimages.map imageEntry

def parentHeight (n : Nat) := (n + (2^64 - 1)) % 2^64

def drain (cut : Nat) : List Ref → List Maintenance
  | [] => []
  | item :: rest => .pop item ::
    if item.height > cut then [.restore item]
    else .release item :: drain cut rest

def cap (c : Cache) : List Maintenance :=
  let limit := c.dirtyMiB * 1024 * 1024
  if c.nodes > limit ∨ c.images > imageLimit then
    [.cap (Int.ofNat limit - Int.ofNat idealBatch) c.capError]
  else []

def flush (c : Cache) (cut : Nat) : List Maintenance :=
  if c.elapsed > c.interval then
    .lookup cut :: match c.chosenRoot with
    | none => []
    | some root => [.flush root c.flushError, .reset cut]
  else []

def maintain (x : Input) : List Maintenance :=
  let n := x.block.height
  .reference x.root :: .push ⟨x.root, n⟩ ::
    if n ≤ window then [] else
      let cut := n - window
      .measure :: (cap x.cache ++ flush x.cache cut ++ drain cut x.cache.queue)

def mode (path archive : Bool) : Mode :=
  if path then .path else if archive then .archive else .cached

def persistTrie (x : Input) : Outcome :=
  match x.mode with
  | .path => ⟨.success, []⟩
  | .archive =>
    match x.archiveError with
    | some e => ⟨.error .archive e, [.archive x.root]⟩
    | none => ⟨.success, [.archive x.root, .ack .archive]⟩
  | .cached => ⟨.success, [.maintain (maintain x)]⟩

def writeState (x : Input) : Outcome :=
  let call := Action.commit x.block.height x.deleteEmpty
  match x.stateError with
  | some e => ⟨.error .state e, [call]⟩
  | none => before [call, .ack .state] (persistTrie x)

def writeBlockWithState (x : Input) : Outcome :=
  let get := Action.getTD x.block.parent (parentHeight x.block.height)
  match x.parentTD with
  | none => ⟨.error .ancestor 0, [get]⟩
  | some ptd =>
    let batch := Action.write (blockBatch x.block ptd)
    if x.batchFailed then ⟨.critical, [get, batch]⟩
    else before [get, batch, .ack .batch] (writeState x)

end Ghost.Storage
