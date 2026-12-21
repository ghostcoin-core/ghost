import Machine

namespace Ghost.Guard

/-- Sufficient-gas execution. GAS is consumed only as the first argument
of a call. The outcome supplied by the world includes gas failure. -/
def execute (w : World) (s : State) (op : Op) : Option State :=
  let put := fun stk => some {s with stack := stk}
  match op, s.stack with
  | .push _ n, xs => put (n :: xs)
  | .dest, _ => some s
  | .pop, _ :: xs => put xs
  | .dup, x :: xs => put (x :: x :: xs)
  | .swap, x :: y :: z :: xs => put (z :: y :: x :: xs)
  | .add, x :: y :: xs => put (((x + y) % wrap) :: xs)
  | .lt, x :: y :: xs => put (bit (decide (x < y)) :: xs)
  | .gt, x :: y :: xs => put (bit (decide (y < x)) :: xs)
  | .eq, x :: y :: xs => put (bit (decide (x = y)) :: xs)
  | .zero, x :: xs => put (bit (decide (x = 0)) :: xs)
  | .band, x :: y :: xs => put ((x &&& y) :: xs)
  | .shl, x :: y :: xs => put (shiftLeft y x :: xs)
  | .shr, x :: y :: xs => put (shiftRight y x :: xs)
  | .data, i :: xs => put (w.data i :: xs)
  | .size, xs => put (w.size :: xs)
  | .time, xs => put (w.timestamp :: xs)
  | .number, xs => put (w.number :: xs)
  | .gas, xs => put (0 :: xs)
  | .store, i :: v :: xs => some ⟨xs, .word i v :: s.writes, s.calls⟩
  | .copy, i :: j :: n :: xs => some ⟨xs, .copy i j n :: s.writes, s.calls⟩
  | .load, i :: xs => do
    let value ← readReply w i s.writes
    put (value :: xs)
  | .query, _ :: t :: a :: n :: d :: r :: xs =>
    some (invoke w ⟨true, t, 0, a, n, d, r, s.writes⟩ xs s.calls)
  | .call, _ :: t :: v :: a :: n :: d :: r :: xs =>
    some (invoke w ⟨false, t, v, a, n, d, r, s.writes⟩ xs s.calls)
  | _, _ => none

def straight (w : World) (s : State) : List Op → Option State
  | [] => some s
  | op :: ops => (execute w s op).bind (fun t => straight w t ops)

end Ghost.Guard
