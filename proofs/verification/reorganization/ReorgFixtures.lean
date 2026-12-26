import ReorgEffects

namespace Ghost.Reorganization
open HeadPublication

-- Labels name complete header and transaction hashes. Zero represents an
-- absent marker or a missing transaction lookup. All fixture transactions
-- have a strictly positive block number.
structure Snapshot where
  head : Nat
  markers : List Nat
  transactions : List Nat
  cached : Bool
  deriving DecidableEq

structure Row where
  initial : List Block
  left : List Block
  right : List Block
  tip : Block
  extra : Option (Nat × Nat)
  heights : Nat
  watch : List Nat
  failure : Option Failure
  afterReorg : Snapshot
  afterHead : Snapshot

def start (r : Row) : Store :=
  let s := replay (fun _ => .moved) (fun _ => []) r.initial
  match r.extra with
  | none => s
  | some (n,h) => put s ⟨.canonical n, fixed 32 h⟩

def observe (r : Row) (s : Store) (cached : Bool) : Snapshot :=
  ⟨readBlockHash s, (List.range r.heights).map fun n => hashOf (s (.canonical n)),
   r.watch.map fun t => unpack (s (.tx t)), cached⟩

def execute (r : Row) : Option Failure × Snapshot × Snapshot :=
  let s := start r
  let i := fun (_ : Block) => Index.moved
  let result := walk r.left r.right
  let cached := (remaining (some ⟨0,0,0⟩) result).isSome
  match result with
  | .stop e => (some e, observe r s cached, observe r s cached)
  | .ok p =>
    let partialDB := replay i s (intermediate p)
    let scan := (List.range' (cutoff p + 1) r.heights).map fun n =>
      hashOf (partialDB (.canonical n))
    (none, observe r (cleaned i s p scan) cached, observe r (publish i s p scan r.tip) cached)

def agrees (r : Row) := execute r == (r.failure, r.afterReorg, r.afterHead)

end Ghost.Reorganization
