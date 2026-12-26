-- Generated from the pinned node's chain and transaction helpers.
import ReorgTypes

namespace Ghost.Reorganization
open HeadPublication

def lower (target : Nat) : List Block → List Block × List Block
  | [] => ([], [])
  | b :: bs =>
    if b.head.number != target then
      let r := lower target bs
      (b :: r.1, r.2)
    else ([], b :: bs)

def align : List Block → List Block → Search
  | [], _ => .stop .old
  | _ :: _, [] => .stop .replacement
  | a :: as, b :: bs =>
    if a.head.hash == b.head.hash then .ok ⟨a, [], []⟩
    else extend [a] [b] (align as bs)

def walk : List Block → List Block → Search
  | [], _ => .stop .current
  | _ :: _, [] => .stop .replacement
  | a :: as, b :: bs =>
    if a.head.number > b.head.number then
      let r := lower b.head.number (a :: as)
      extend r.1 [] (align r.2 (b :: bs))
    else
      let r := lower a.head.number (b :: bs)
      extend [] r.1 (align (a :: as) r.2)

-- Cache state for any given transaction immediately after the walk.
def remaining (prior : Option Location) : Search → Option Location
  | .stop _ => prior
  | .ok _ => none

def difference (a b : List Nat) := a.filter fun t => !b.contains t

def deletion (p : Plan) := difference (txs p.dropped) (txs (intermediate p))

-- Finite observations at consecutive slots. The first zero stops the
-- read loop. A later nonzero marker is never reached after this stop.
def prune (height : Nat) : List Nat → List Nat
  | [] => []
  | h :: tail =>
    if h == 0 then [] else height :: prune ((height + 1) % (2^64)) tail

def obsolete (p : Plan) (reads : List Nat) := prune ((cutoff p + 1) % (2^64)) reads

def replay (modes : Block → Index) (s : Store) (bs : List Block) : Store :=
  bs.foldl (fun db b => install db (pending b (modes b))) s

def cleanKeys (p : Plan) (reads : List Nat) :=
  (deletion p).map Key.tx ++ (obsolete p reads).map Key.canonical

def remove (s : Store) (k : Key) : Store := fun x => if x = k then [] else s x

def cleaned (modes : Block → Index) (s : Store) (p : Plan) (reads : List Nat) : Store :=
  (cleanKeys p reads).foldl remove (replay modes s (intermediate p))

def publish (modes : Block → Index) (s : Store) (p : Plan) (reads : List Nat) (tip : Block) : Store :=
  install (cleaned modes s p reads) (pending tip (modes tip))

end Ghost.Reorganization
