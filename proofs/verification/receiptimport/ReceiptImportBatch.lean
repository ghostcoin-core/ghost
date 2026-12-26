import ReceiptImportHead

namespace Ghost.ReceiptImport

theorem threshold (batch : Buffer) : full batch = true ↔ batch.bytes ≥ 100 * 1024 := by
  simp [full, limitBytes]

theorem resetAt (batch : Buffer) (p : Pair) :
    let n := batch.bytes + p.1.access.bytes
    nextBuffer (add batch p) = if n ≥ 102400 then {} else ⟨batch.pairs ++ [p], n⟩ := by
  simp [nextBuffer, full, add, limitBytes]

theorem firstCrossing (batch : Buffer) (p : Pair) :
    (nextBuffer (add batch p)).bytes < 102400 := by
  rw [resetAt]
  split <;> simp_all

theorem failedBatch (b : Buffer) (e : Fault) (reset : Bool) (next : Result) :
    flush b (some e) reset next = ⟨0, some e, [.write b.pairs b.bytes]⟩ := rfl

theorem flushed (b : Buffer) (next : Result) :
    flush b none true next =
      before [.write b.pairs b.bytes, .ack b.pairs, .reset] next := rfl

theorem finalPartial (c : Live) (tip : Key) (b : Buffer) (pending : b.bytes > 0)
    (done : c.lastError = none) :
    finish c tip b = ⟨0, none, .write b.pairs b.bytes :: .ack b.pairs ::
      (updateHead c.choice tip).actions⟩ := by
  rw [finish, if_pos pending, done]
  rfl

theorem noEmptyWrite (c : Live) (tip : Key) (b : Buffer) (empty : b.bytes = 0) :
    finish c tip b = ok (updateHead c.choice tip).actions := by
  simp [finish, empty]

theorem finalFailure (c : Live) (tip : Key) (b : Buffer) (pending : b.bytes > 0)
    (e : Fault) (err : c.lastError = some e) :
    finish c tip b = ⟨0, some e, [.write b.pairs b.bytes]⟩ := by
  rw [finish, if_pos pending, err]
  rfl

theorem writeOrder (skip : Bool) (batch : Buffer) (p : Pair) (r : Result) :
    let b := add batch p
    (stage skip batch p r).actions =
      (if skip then [] else [Event.absent p.1.key]) ++
      [Event.body p.1.key, .receipts p] ++
      (if b.bytes ≥ 102400 then flush b p.1.access.flushError true r else r).actions := by
  cases skip <;> simp [stage, before, full, limitBytes]

def bodies (as : List Event) := as.filterMap fun a =>
  match a with
  | .body k => some k
  | _ => none

structure Report where
  index : Nat := 0
  error : Option Fault := none
  skipped : List Pair := []
  bodies : List Key := []
  pairs : List Pair := []
  ack : List Pair := []
  heads : List Key := []

def report (r : Result) : Report :=
  ⟨r.index, r.error, ignored r.actions, bodies r.actions, staged r.actions,
   committed r.actions, published r.actions⟩

theorem skippedReport (p : Pair) (r : Result) :
    report (before [.ignore p] r) = {report r with skipped := p :: (report r).skipped} := rfl

theorem failedReport (skip : Bool) (b : Buffer) (p : Pair) (r : Result)
    (heavy : full (add b p) = true) (e : Fault) (err : p.1.access.flushError = some e) :
    report (stage skip b p r) =
      {error := some e, bodies := [p.1.key], pairs := [p]} := by
  cases skip <;> simp [stage, heavy, err, failedBatch] <;> rfl

def prependReport (batch : Buffer) (p : Pair) (z : Report) : Report :=
  {z with
    bodies := p.1.key :: z.bodies
    pairs := p :: z.pairs
    ack := if full batch then batch.pairs ++ z.ack else z.ack}

theorem stageReport (skip : Bool) (b : Buffer) (p : Pair) (r : Result)
    (ok : full (add b p) = true → p.1.access.flushError = none) :
    report (stage skip b p r) = prependReport (add b p) p (report r) := by
  cases h : full (add b p) with
  | false => cases skip <;> simp [stage, h, prependReport] <;> rfl
  | true => cases skip <;> simp [stage, h, prependReport, ok h, flushed] <;> rfl

theorem updateBodies (c : Choice) (tip : Key) :
    bodies (updateHead c tip).actions = [] := by
  unfold updateHead
  split
  · rfl
  · dsimp only
    split
    · split <;> rfl
    · rfl

theorem doneReport (c : Live) (tip : Key) (b : Buffer)
    (positive : b.bytes = 0 → b.pairs = [])
    (sent : b.bytes > 0 → c.lastError = none) :
    report (finish c tip b) =
      {ack := b.pairs, heads := published (updateHead c.choice tip).actions} := by
  obtain ⟨_, a, e, f⟩ := updateEffects c.choice tip
  by_cases h : b.bytes = 0
  · rw [noEmptyWrite c tip b h]
    simp [report, ok, a, e, f, updateBodies, positive h]
  · have n := Nat.pos_of_ne_zero h
    rw [finalPartial c tip b n (sent n)]
    change {report (ok (updateHead c.choice tip).actions) with
      ack := b.pairs ++ committed (updateHead c.choice tip).actions} = _
    simp [report, ok, a, e, f, updateBodies]

#print axioms threshold
#print axioms resetAt
#print axioms firstCrossing
#print axioms failedBatch
#print axioms flushed
#print axioms finalPartial
#print axioms noEmptyWrite
#print axioms finalFailure
#print axioms writeOrder
#print axioms skippedReport
#print axioms failedReport
#print axioms stageReport
#print axioms updateBodies
#print axioms doneReport

end Ghost.ReceiptImport
