import ReceiptWalk

namespace Ghost.ReceiptFields

-- Missing data and an RLP framing error are both represented by none.
-- Decoded, empty arrays remain distinguishable from absent data.
def unpack : List Stored → Option (List Raw)
  | [] => some []
  | x :: xs => do
    let head ← fresh x
    let tail ← unpack xs
    return head :: tail

def readRaw (stored : Option (List Stored)) := stored.bind unpack

-- ReadLogs calls receiptLogs.DecodeRLP. It reads the stored body of each
-- event, without running setStatus, DeriveFields or recomputing the bloom.
def readLogs (stored : Option (List Stored)) :=
  stored.map fun xs => xs.map Stored.logs

def readFull (h : Context) (body : Option (List Tx)) (stored : Option (List Stored)) := do
  let rows ← readRaw stored
  let txs ← body
  derive h txs rows

theorem unpackOk {xs : List Stored} {rs : List Raw} (ok : unpack xs = some rs) :
    rs.map persist = xs ∧ (∀ r ∈ rs, normalized r.status) ∧
    rs.map Raw.logs = xs.map Stored.logs ∧ rs.length = xs.length := by
  induction xs generalizing rs with
  | nil => simp [unpack] at ok; simp [ok]
  | cons x xs ih =>
    cases a : fresh x with
    | none => simp [unpack,a] at ok
    | some r =>
      cases b : unpack xs with
      | none => simp [unpack,a,b] at ok
      | some rest =>
        obtain ⟨kept, valid, logs, _⟩ := freshBack a
        obtain ⟨same, all, values, len⟩ := ih b
        simp [unpack,a,b] at ok
        subst rs
        simp [kept, valid, logs, same, values, len]
        exact all

theorem unpackIff (xs : List Stored) :
    (unpack xs).isSome = true ↔ ∀ x ∈ xs, validTag x.tag := by
  induction xs with
  | nil => simp [unpack]
  | cons x xs ih =>
    have check : (fresh x).isSome = true ↔ validTag x.tag := by
      simp [fresh, statusIff]
    cases a : fresh x <;> cases b : unpack xs <;>
      simp [unpack, a, b, ← check, ← ih]

theorem persisted (rs : List Raw) (valid : ∀ r ∈ rs, normalized r.status) :
    unpack (rs.map persist) = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have ok := valid r (by simp)
    have tail := ih (fun t mem => valid t (List.mem_cons_of_mem _ mem))
    simp [unpack, tail, fresh, persist, tagBack ok]

theorem fullIff (h : Context) (txs : List Tx) (xs : List Stored) :
    (readFull h (some txs) (some xs)).isSome = true ↔
    txs.length = xs.length ∧ ∀ x ∈ xs, validTag x.tag := by
  cases decoded : unpack xs with
  | none => simp [readFull, readRaw, decoded, ← unpackIff]
  | some rs =>
    have count := (unpackOk decoded).2.2.2
    by_cases same : txs.length = xs.length <;>
      simp [readFull, readRaw, decoded, ← unpackIff, derive, nodeMismatch, count, same]

theorem absent (h : Context) (body : Option (List Tx)) (xs : Option (List Stored)) :
    readFull h body none = none ∧ readFull h none xs = none ∧
    readFull h (some []) (some []) = some [] := by
  cases e : readRaw xs <;> simp [readFull, e, show readRaw none = none by rfl,
    show readRaw (some []) = some [] by rfl, derive, nodeMismatch, walk]

theorem readBack (h : Context) (xs : List Pair)
    (valid : ∀ r ∈ xs.map Prod.snd, normalized r.status) :
    readFull h (some (xs.map Prod.fst)) (some ((xs.map Prod.snd).map persist)) =
      some (walk h initial xs) := by
  unfold readFull readRaw
  rw [Option.bind_some, persisted _ valid]
  apply (deriveIff _ _ _ _).mpr
  exact ⟨by simp, by rw [← List.zip_of_prod (xs := xs) rfl rfl]⟩

theorem rawAgrees (h : Context) {txs : List Tx} {xs : List Stored} {rs : List Receipt}
    (ok : readFull h (some txs) (some xs) = some rs) :
    readLogs (some xs) = some ((rs.map Receipt.logs).map (List.map Event.body)) := by
  cases decoded : unpack xs with
  | none => simp [readFull,readRaw,decoded] at ok
  | some rows =>
    simp only [readFull,readRaw,Option.bind_some,decoded] at ok
    obtain ⟨len,rfl⟩ := (deriveIff _ _ _ _).mp ok
    have sequence (c : Cursor) (ps : List Pair) :
        ((walk h c ps).map Receipt.logs).map (List.map Event.body) =
          (ps.map Prod.snd).map Raw.logs := by
      induction ps generalizing c with
      | nil => rfl
      | cons x ps ih =>
        simp [walk,line,nodeReceipt,(stampValues _ _ _ _ _).1,ih]
    rw [sequence, List.map_snd_zip (by omega), (unpackOk decoded).2.2.1]
    rfl

-- collectLogs is given a block. It marks each reconstructed event as
-- removed on rollback. A count mismatch is logged and leaves raw events.
def rawEvent (p : Payload) : Event := ⟨p,0,0,0,0,0,false⟩
def mark (removed : Bool) (e : Event) : Event := {e with removed}

def collect (h : Context) (txs : List Tx) (xs : Option (List Stored)) (removed : Bool) :=
  let raw := (readRaw xs).getD []
  let events := match derive h txs raw with
    | none => (raw.flatMap Raw.logs).map rawEvent
    | some rs => flatten rs
  events.map (mark removed)

theorem collected {h : Context} {txs : List Tx} {xs : Option (List Stored)}
    {rs : List Receipt} (ok : readFull h (some txs) xs = some rs) (removed : Bool) :
    collect h txs xs removed = (flatten rs).map (mark removed) ∧
    ∀ e ∈ collect h txs xs removed, e.removed = removed := by
  cases raw : readRaw xs with
  | none => simp [readFull,raw] at ok
  | some rows =>
    simp [readFull,raw] at ok
    simp [collect,raw,ok,mark]

theorem unmatched {h : Context} {txs : List Tx} {xs : Option (List Stored)}
    {raw : List Raw} (decoded : readRaw xs = some raw)
    (mismatch : txs.length ≠ raw.length) (removed : Bool) :
    readFull h (some txs) xs = none ∧
    collect h txs xs removed = ((raw.flatMap Raw.logs).map rawEvent).map (mark removed) := by
  simp [readFull, collect, decoded, derive, nodeMismatch, mismatch]

end Ghost.ReceiptFields

#print axioms Ghost.ReceiptFields.unpackOk
#print axioms Ghost.ReceiptFields.unpackIff
#print axioms Ghost.ReceiptFields.persisted
#print axioms Ghost.ReceiptFields.fullIff
#print axioms Ghost.ReceiptFields.absent
#print axioms Ghost.ReceiptFields.readBack
#print axioms Ghost.ReceiptFields.rawAgrees
#print axioms Ghost.ReceiptFields.collected
#print axioms Ghost.ReceiptFields.unmatched
