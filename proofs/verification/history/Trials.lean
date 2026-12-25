import Recovery

namespace Ghost.History

-- Small deterministic fixtures. The pair (height, label) identifies one
-- concrete header. Label 0 belongs to the original chain, 1 to a replacement.
structure Trial where
  old : Nat
  tip : Nat
  shared : Nat
  checks : Checks
  missing : Option Block
  badRecords : Option Nat
  failAt : Nat

structure Report where
  status : Exit
  calls : List Block
  commits : List Block
  reset : Bool
  last : Option Block
  deriving DecidableEq, Repr

structure WalkReport where
  first : Nat
  span : Nat
  count : Nat
  last : Nat

private def asReport (out : Published) (calls : List Block) : Report :=
  ⟨out.status, calls, out.heads, false, out.rows.getLast?⟩

private def available (t : Trial) (b : Block) := decide (some b ≠ t.missing)

-- Stop at the first failed batch even when more records are available.
private def callbacks (t : Trial) (initial : List Block) (budget : Nat) :
    Buffer → List Block → List Block → Report
  | s, calls, [] => asReport (publish initial s .ok budget) calls
  | s, calls, b :: rest =>
    if !available t b then asReport (publish initial s .header budget) calls else
    let called := calls ++ [b]
    if t.badRecords = some b.number then asReport (publish initial s .records budget) called else
    let next := enqueue (fun id => decide (id.number % 3 ≠ 1)) s b
    if budget < next.batches.length then asReport (publish initial next .write budget) called
    else callbacks t initial budget next called rest

-- failAt is one-based. Injected batch failures here are on the revert or
-- apply paths. Interrupted reset is measured separately before reopening.
def predict (t : Trial) : Report :=
  let x : Branch := fun _ => 0
  let y : Branch := fun n => if n < t.shared then 0 else 1
  let r := route x y t.old t.tip t.checks (available t)
  let old := branch x (t.old + 1)
  let undo := removed x t.old r
  let budget := if t.failAt = 0 then undo.length + t.tip + 1 else t.failAt - 1
  if r = .stop then ⟨.header, [], [], false, old.getLast?⟩
  else if budget < undo.length then
    let done := undo.take budget
    ⟨.write, [], done, false, (rewind old done).bind List.getLast?⟩
  else
    let initial := (base x t.old r).getD []
    let rows := incoming y t.tip r
    -- Every sync fixture spans fewer than 256 heights. With width one the
    -- initial descent reads every header above the first before callbacks.
    let result : Report := if (rows.drop 1).any (fun b => !available t b) then
        ⟨.header, [], [], false, initial.getLast?⟩
      else callbacks t initial (budget - undo.length) {} [] rows
    { result with commits := undo ++ result.commits, reset := decide (r = .rebuild) }

end Ghost.History
