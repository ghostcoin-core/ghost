import ReceiptRoute

namespace Ghost.ReceiptFields

abbrev Pair := Tx × Raw

def next (c : Cursor) (x : Pair) : Cursor :=
  ⟨nodeNextTx c.tx, c.log + x.2.logs.length, x.2.total⟩

def finish (c : Cursor) : List Pair → Cursor
  | [] => c
  | x :: xs => finish (next c x) xs

def bodies (xs : List Pair) := xs.flatMap fun x => x.2.logs

def line (h : Context) (c : Cursor) (x : Pair) : Receipt :=
  nodeReceipt h c x.1 x.2 (stamp h x.1 c.tx c.log x.2.logs)

def walk (h : Context) (c : Cursor) : List Pair → List Receipt
  | [] => []
  | x :: xs => line h c x :: walk h (next c x) xs

def flatten (rs : List Receipt) := rs.flatMap Receipt.logs

def derive (h : Context) (txs : List Tx) (rows : List Raw) : Option (List Receipt) :=
  if nodeMismatch txs.length rows.length then none else some (walk h initial (txs.zip rows))

variable (h : Context) (c : Cursor)

theorem positions (xs : List Pair) :
    (finish c xs).tx = c.tx + xs.length ∧
    (finish c xs).log = c.log + (bodies xs).length := by
  induction xs generalizing c with
  | nil => simp [finish, bodies]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (next c x)
    simp [finish, bodies, next, nodeNextTx] at a b ⊢
    omega

theorem walkAppend (xs ys : List Pair) :
    walk h c (xs ++ ys) = walk h c xs ++ walk h (finish c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp [walk, finish, ih]

theorem receipts (xs : List Pair) :
    (walk h c xs).length = xs.length ∧
    (walk h c xs).map Receipt.kind = xs.map (fun p => p.1.kind) ∧
    (walk h c xs).map Receipt.hash = xs.map (fun p => p.1.hash) ∧
    (walk h c xs).map Receipt.status = xs.map (fun p => p.2.status) ∧
    (walk h c xs).map Receipt.total = xs.map (fun p => p.2.total) := by
  induction xs generalizing c with
  | nil => simp [walk]
  | cons x xs ih =>
    obtain ⟨len,kinds,hashes,states,totals⟩ := ih (next c x)
    simp [walk, line, nodeReceipt, len, kinds, hashes, states, totals]

theorem txPositions (xs : List Pair) :
    (walk h c xs).map Receipt.txIndex = List.range' c.tx xs.length := by
  induction xs generalizing c with
  | nil => simp [walk]
  | cons x xs ih =>
    simp [walk, line, nodeReceipt, ih, next, nodeNextTx, List.range'_succ]

theorem receiptAt (before after : List Pair) (x : Pair) :
    (walk h c (before ++ x :: after))[before.length]? = some (line h (finish c before) x) := by
  rw [walkAppend, List.getElem?_append_right (by simp [(receipts h c before).1])]
  simp [(receipts h c before).1, walk]

theorem eventAt (before after : List Pair) (tx : Tx) (s : Status) (total : Nat)
    (lo hi : List Payload) (p : Payload) :
    let x : Pair := (tx,⟨s,total,lo ++ p :: hi⟩)
    let rs := walk h c (before ++ x :: after)
    rs[before.length]?.bind (fun row => row.logs[lo.length]?) =
      some ⟨p,h.number,h.hash,tx.hash,c.tx + before.length,
        (c.log + (bodies before).length + lo.length) % width,false⟩ := by
  simp only [receiptAt, Option.bind_some, line, nodeReceipt, stampAt,
    (positions c before).1, (positions c before).2]

theorem flattened (xs : List Pair) :
    (flatten (walk h c xs)).map Event.body = bodies xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    change (stamp h x.1 c.tx c.log x.2.logs ++ flatten (walk h (next c x) xs)).map Event.body =
      x.2.logs ++ bodies xs
    rw [List.map_append, (stampValues _ _ _ _ _).1, ih]

theorem serials (xs : List Pair) :
    (flatten (walk h c xs)).map Event.index =
      (List.range' c.log (bodies xs).length).map (· % width) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    change (stamp h x.1 c.tx c.log x.2.logs ++ flatten (walk h (next c x) xs)).map Event.index =
      (List.range' c.log (x.2.logs ++ bodies xs).length).map _
    rw [List.map_append, stampOrder, ih, List.length_append, ← List.range'_append, List.map_append]
    simp [next]

theorem consecutive (xs : List Pair) (word : c.log + (bodies xs).length ≤ width) :
    (flatten (walk h c xs)).map Event.index = List.range' c.log (bodies xs).length ∧
    ((flatten (walk h c xs)).map Event.index).Nodup := by
  have same : (flatten (walk h c xs)).map Event.index = List.range' c.log (bodies xs).length := by
    rw [serials]
    suffices (List.range' c.log (bodies xs).length).map (· % width) =
        (List.range' c.log (bodies xs).length).map id by simpa using this
    apply List.map_congr_left
    intro n mem
    obtain ⟨i, lt, h⟩ := List.mem_range'.mp mem
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨same, by rw [same]; exact List.nodup_range'⟩

theorem deriveIff (txs : List Tx) (rows : List Raw) (rs : List Receipt) :
    derive h txs rows = some rs ↔
    txs.length = rows.length ∧ rs = walk h initial (txs.zip rows) := by
  by_cases ok : txs.length = rows.length <;> simp [derive, nodeMismatch, ok]
  exact eq_comm

theorem inOrder {txs : List Tx} {rows : List Raw} {rs : List Receipt}
    (ok : derive h txs rows = some rs) :
    rs.length = txs.length ∧ rs.map Receipt.kind = txs.map Tx.kind ∧
    rs.map Receipt.hash = txs.map Tx.hash ∧ rs.map Receipt.status = rows.map Raw.status ∧
    rs.map Receipt.total = rows.map Raw.total ∧
    (flatten rs).map Event.body = rows.flatMap Raw.logs := by
  obtain ⟨len,rfl⟩ := (deriveIff h txs rows rs).mp ok
  obtain ⟨num,kinds,hashes,states,totals⟩ := receipts h initial (txs.zip rows)
  have txList := List.map_fst_zip (show txs.length ≤ rows.length by omega)
  have rawList := List.map_snd_zip (show rows.length ≤ txs.length by omega)
  rw [num, kinds, hashes, states, totals, flattened, List.length_zip, len, Nat.min_self]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using congrArg (List.map Tx.kind) txList
  · simpa using congrArg (List.map Tx.hash) txList
  · simpa using congrArg (List.map Raw.status) rawList
  · simpa using congrArg (List.map Raw.total) rawList
  · simpa [bodies, List.flatMap_map] using congrArg (List.flatMap Raw.logs) rawList

end Ghost.ReceiptFields

#print axioms Ghost.ReceiptFields.positions
#print axioms Ghost.ReceiptFields.walkAppend
#print axioms Ghost.ReceiptFields.receipts
#print axioms Ghost.ReceiptFields.txPositions
#print axioms Ghost.ReceiptFields.receiptAt
#print axioms Ghost.ReceiptFields.eventAt
#print axioms Ghost.ReceiptFields.flattened
#print axioms Ghost.ReceiptFields.serials
#print axioms Ghost.ReceiptFields.consecutive
#print axioms Ghost.ReceiptFields.deriveIff
#print axioms Ghost.ReceiptFields.inOrder
