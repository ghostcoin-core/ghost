import ReceiptReaders
import BlockGasTrace

namespace Ghost.ReceiptFields

open Ghost.BlockGas (Meter Input Trace forecast needed fits charge receiptSum run runIff)

-- The first receipt uses its full cumulative amount. Later subtractions
-- are on uint64. Ordered totals restore the mathematical difference.
theorem gasExact {i prev current : Nat} (start : i = 0 → prev = 0)
    (ordered : prev ≤ current) (bound : current < width) :
    nodeGas i prev current = current - prev ∧
    nodeGas i prev current + prev = current := by
  by_cases first : i = 0
  · simp [nodeGas, first, start first]
  rw [nodeGas, if_neg first, show current + width - prev = current - prev + width by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

def ordered (prev : Nat) : List Pair → Prop
  | [] => True
  | x :: xs => prev ≤ x.2.total ∧ x.2.total < width ∧ ordered x.2.total xs

theorem gasSum (h : Context) (c : Cursor) (xs : List Pair)
    (start : c.tx = 0 → c.previous = 0) (ok : ordered c.previous xs) :
    c.previous + ((walk h c xs).map Receipt.gas).sum = (finish c xs).previous := by
  induction xs generalizing c with
  | nil => simp [walk,finish]
  | cons x xs ih =>
    obtain ⟨le, limit, rest⟩ := ok
    have head := (gasExact start le limit).2
    have tail := ih (next c x) (by simp [next,nodeNextTx]) rest
    change x.2.total + _ = _ at tail
    simp only [walk, finish, List.map_cons, line, nodeReceipt, List.sum_cons]
    omega

-- Only kind, status and cumulative gas must agree. All transaction
-- identities, destinations, fee fields and log values remain arbitrary.
def retained (x : Pair) := (x.1.kind, x.2.status, x.2.total)
def storedSummary (x : Ghost.BlockGas.Receipt) :=
  (x.kind, Status.mk (if x.success then 1 else 0) [], x.total)

def summary (r : Receipt) : Ghost.BlockGas.Receipt :=
  ⟨r.kind, r.status.code == 1, r.gas, r.total⟩

theorem canonicalStatuses {ps : List Pair} {rs : List Ghost.BlockGas.Receipt}
    (same : ps.map retained = rs.map storedSummary) :
    ∀ r ∈ ps.map Prod.snd, normalized r.status := by
  intro r mem
  obtain ⟨p, atPair, rfl⟩ := List.mem_map.mp mem
  have existsReceipt := List.mem_map.mpr (show ∃ p' ∈ ps, retained p' = retained p from ⟨p,atPair,rfl⟩)
  rw [same] at existsReceipt
  obtain ⟨line, _, fields⟩ := List.mem_map.mp existsReceipt
  have status := congrArg (fun q => q.2.1) fields
  change (⟨if line.success then 1 else 0, []⟩ : Status) = p.2.status at status
  cases success : line.success <;> simp [success] at status <;>
    rw [← status] <;> simp [normalized]

theorem restored (h : Context) (c : Cursor) (m : Meter) (n : Nat) (xs : List Input)
    (ps : List Pair) (balanced : m.balanced n) (ok : fits m xs)
    (prior : c.previous = m.used) (start : c.tx = 0 → c.previous = 0)
    (same : ps.map retained = (forecast m xs).receipts.map storedSummary) :
    (walk h c ps).map summary = (forecast m xs).receipts := by
  induction xs generalizing c m ps with
  | nil =>
    simp [forecast] at same
    simp [same,walk,forecast]
  | cons x xs ih =>
    cases ps with
    | nil => simp [forecast, Ghost.BlockGas.insert] at same
    | cons p ps =>
      obtain ⟨step, rest⟩ := ok
      obtain ⟨bal, bound, _, le⟩ := Ghost.BlockGas.bounded m n x balanced step
      simp only [forecast, Ghost.BlockGas.insert, List.map_cons, List.cons.injEq] at same
      obtain ⟨head, tail⟩ := same
      simp only [retained, storedSummary, Ghost.BlockGas.line, Prod.mk.injEq] at head
      obtain ⟨kind, state, cumulative⟩ := head
      have used := (gasExact start (show c.previous ≤ p.2.total by omega)
        (show p.2.total < width by rw [cumulative]; exact bound)).2
      have gas : nodeGas c.tx c.previous p.2.total = (needed x).net := by
        change p.2.total = m.used + (needed x).net at cumulative
        omega
      have suffix := ih (next c p) (m.next x) ps bal rest cumulative
        (by simp [next, nodeNextTx]) tail
      simp only [forecast, Ghost.BlockGas.insert, walk, List.map_cons, suffix, List.cons.injEq]
      refine ⟨?_,trivial⟩
      rw [cumulative] at gas
      cases success : (needed x).success <;>
        simp [summary,line,nodeReceipt,Ghost.BlockGas.line,kind,state,gas,cumulative,success]

theorem receiptReplay (h : Context) (n : Nat) (xs : List Input) (trace : Trace)
    (ps : List Pair) (word : n < Ghost.BlockGas.cap)
    (ready : ∀ x ∈ xs, x.ready)
    (succeeded : run ⟨n,0⟩ xs = some trace)
    (same : ps.map retained = trace.receipts.map storedSummary) :
    ∃ rs, readFull h (some (ps.map Prod.fst)) (some ((ps.map Prod.snd).map persist)) = some rs ∧
      rs.map summary = trace.receipts ∧ (rs.map Receipt.gas).sum = charge xs := by
  have balanced : Meter.balanced ⟨n,0⟩ n := ⟨rfl,word⟩
  obtain ⟨ok,rfl⟩ := (runIff _ _ _ balanced ready trace).mp succeeded
  have exactRows := restored h initial ⟨n,0⟩ n xs ps balanced ok rfl (fun _ => rfl) same
  refine ⟨_,readBack h ps (canonicalStatuses same),exactRows,?_⟩
  have total := receiptSum ⟨n,0⟩ xs
  rw [← exactRows, List.map_map] at total
  exact total

end Ghost.ReceiptFields

#print axioms Ghost.ReceiptFields.gasExact
#print axioms Ghost.ReceiptFields.gasSum
#print axioms Ghost.ReceiptFields.canonicalStatuses
#print axioms Ghost.ReceiptFields.restored
#print axioms Ghost.ReceiptFields.receiptReplay
