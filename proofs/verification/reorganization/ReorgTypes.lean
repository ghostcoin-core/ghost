import HeadMarkers

namespace Ghost.Reorganization
open HeadPublication

-- Each list contains the starting block and the results of successive
-- parent reads, newest first. A missing read terminates a finite input.
inductive Failure where
  | current | old | replacement
  deriving DecidableEq

structure Plan where
  anchor : Block
  dropped : List Block
  added : List Block
  deriving DecidableEq

inductive Search where
  | stop (why : Failure)
  | ok (p : Plan)
  deriving DecidableEq

def extend (old new : List Block) : Search → Search
  | .stop e => .stop e
  | .ok p => .ok ⟨p.anchor, old ++ p.dropped, new ++ p.added⟩

def txs (bs : List Block) := bs.flatMap Block.transactions

-- Ignore the candidate here. writeBlockAndSetHead installs it only
-- after reorg has completed its reads, earlier writes and cleanup.
def intermediate (p : Plan) := p.added.tail.reverse

def cutoff (p : Plan) :=
  match p.added with
  | _ :: b :: _ => b.head.number
  | _ => p.anchor.head.number

def unequal : List Block → List Block → Prop
  | [], [] => True
  | a :: as, b :: bs => a.head.hash ≠ b.head.hash ∧ unequal as bs
  | _, _ => False

def paired (xs ys : List Block) (p : Plan) :=
  ∃ endOld endNew other,
    xs = p.dropped ++ p.anchor :: endOld ∧
    ys = p.added ++ other :: endNew ∧
    p.anchor.head.hash = other.head.hash ∧
    unequal p.dropped p.added

-- Keyed observations of predecessor reads. The arithmetical premise
-- excludes wraparound, and parentHash ties observed hashes together.
def linked (parentHash : Nat → Nat) : List Block → Prop
  | [] | [_] => True
  | x :: y :: rest =>
    x.head.number = y.head.number + 1 ∧ parentHash x.head.hash = y.head.hash ∧
    linked parentHash (y :: rest)

end Ghost.Reorganization
