import BlockGasStep

namespace Ghost.BlockGas

structure Trace where
  meter : Meter
  receipts : List Receipt
  entries : List Processor.Tx
deriving DecidableEq, Repr

def insert (r : Receipt) (tx : Processor.Tx) (t : Trace) : Trace :=
  { t with receipts := r :: t.receipts, entries := tx :: t.entries }

def run (m : Meter) : List Input → Option Trace
  | [] => some ⟨m, [], []⟩
  | x :: xs =>
    match step m x with
    | .ok after r => (run after xs).map (insert r { x.tx with gasAfter := r.total })
    | _ => none

def fits (m : Meter) : List Input → Prop
  | [] => True
  | x :: xs => x.fits m ∧ fits (m.next x) xs

def forecast (m : Meter) : List Input → Trace
  | [] => ⟨m, [], []⟩
  | x :: xs => insert (line m x) (stamped m x) (forecast (m.next x) xs)

def charge (xs : List Input) := (xs.map fun x => (needed x).net).sum

theorem chargeCons (x : Input) (xs : List Input) :
    charge (x::xs) = (needed x).net + charge xs := by simp [charge]

theorem forecastExact (m : Meter) (n : Nat) (xs : List Input) (b : m.balanced n) (p : fits m xs) :
    run m xs = some (forecast m xs) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := p
    rw [run, exactStep m n x b head]
    simp only [ih _ (bounded m n x b head).1 rest, Option.map_some]
    rfl

theorem runIff (m : Meter) (n : Nat) (xs : List Input) (b : m.balanced n)
    (valid : ∀ x ∈ xs, x.ready) (t : Trace) :
    run m xs = some t ↔ fits m xs ∧ t = forecast m xs := by
  constructor
  · intro ok
    suffices p : fits m xs by
      exact ⟨p, Option.some.inj (ok.symm.trans (forecastExact m n xs b p))⟩
    induction xs generalizing m t with
    | nil => trivial
    | cons x xs ih =>
      have ready := valid x (by simp)
      have enough : (needed x).take ≤ m.pool := by
        apply Decidable.byContradiction
        intro short
        simp [run, shortPool m x ready (Nat.lt_of_not_ge short)] at ok
      have head : x.fits m := ⟨ready,enough⟩
      rw [run, exactStep m n x b head] at ok
      obtain ⟨r, rest, _⟩ := Option.map_eq_some_iff.mp ok
      exact ⟨head, ih _ (bounded m n x b head).1 (fun y hy => valid y (by simp [hy])) r rest⟩
  · rintro ⟨p,rfl⟩
    exact forecastExact m n xs b p

theorem total (m : Meter) (n : Nat) (xs : List Input) (b : m.balanced n) (p : fits m xs) :
    (forecast m xs).meter.balanced n ∧
    (forecast m xs).meter.used = m.used + charge xs ∧
    (forecast m xs).meter.pool + charge xs = m.pool := by
  induction xs generalizing m with
  | nil => simp [forecast, b, charge]
  | cons x xs ih =>
    have ⟨next, _, _, _⟩ := bounded m n x b p.1
    have ⟨stable, usage, left⟩ := ih _ next p.2
    simp only [forecast, insert, stable, chargeCons, usage, true_and]
    have bound := p.1.2
    simp only [Meter.next, Cost.net] at left ⊢
    omega

theorem forecastLengths (m : Meter) (xs : List Input) :
    (forecast m xs).receipts.length = xs.length ∧ (forecast m xs).entries.length = xs.length := by
  induction xs generalizing m with
  | nil => simp [forecast]
  | cons x xs ih => simp [forecast, insert, (ih (m.next x)).1, (ih (m.next x)).2]

theorem receiptSum (m : Meter) (xs : List Input) :
    ((forecast m xs).receipts.map Receipt.gas).sum = charge xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => simp [chargeCons, forecast, insert, line, ih]

theorem entries (m : Meter) (xs : List Input) :
    (forecast m xs).entries.map Processor.Tx.receipt = xs.map (fun x => x.tx.receipt) ∧
    (forecast m xs).entries.map Processor.Tx.gasAfter =
      (forecast m xs).receipts.map Receipt.total := by
  induction xs generalizing m with
  | nil => simp [forecast]
  | cons x xs ih =>
    simp [forecast, insert, stamped, line, (ih (m.next x)).1, (ih (m.next x)).2]

theorem lastGas (m : Meter) (xs : List Input) :
    ((forecast m xs).entries.getLast?.map Processor.Tx.gasAfter).getD m.used =
      (forecast m xs).meter.used := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    have next := ih (m.next x)
    simp only [forecast, insert, List.getLast?_cons, stamped]
    cases h : (forecast (m.next x) xs).entries.getLast? <;> simp [h] at next ⊢ <;> exact next

theorem fitsAppend (m : Meter) (xs ys : List Input) :
    fits m (xs ++ ys) ↔ fits m xs ∧ fits (forecast m xs).meter ys := by
  induction xs generalizing m with
  | nil => simp [fits,forecast]
  | cons x xs ih => simp [fits,forecast,insert,ih,and_assoc]

theorem readAt (m : Meter) (xs ys : List Input) (x : Input) :
    (forecast m (xs ++ x :: ys)).receipts[xs.length]? =
      some (line (forecast m xs).meter x) := by
  induction xs generalizing m with
  | nil => rfl
  | cons y xs ih => simp [forecast,insert,ih]

theorem everyReceipt (m : Meter) (n : Nat) (xs ys : List Input) (x : Input)
    (b : m.balanced n) (ok : fits m (xs ++ x :: ys)) :
    m.used + charge xs + (needed x).take ≤ n ∧
    (forecast m (xs ++ x :: ys)).receipts[xs.length]? = some
      ⟨x.tx.kind, (needed x).success, (needed x).net, m.used + charge xs + (needed x).net⟩ ∧
    m.used + charge xs + (needed x).net < cap := by
  obtain ⟨pre,⟨valid,lim⟩,_⟩ := (fitsAppend _ _ _).mp ok
  have ⟨⟨sum,bound⟩, gas, _⟩ := total m n xs b pre
  have back := givesBack x valid
  rw [readAt]
  simp only [line, Meter.next, gas, true_and, Cost.net]
  omega

end Ghost.BlockGas

#print axioms Ghost.BlockGas.chargeCons
#print axioms Ghost.BlockGas.forecastExact
#print axioms Ghost.BlockGas.runIff
#print axioms Ghost.BlockGas.total
#print axioms Ghost.BlockGas.forecastLengths
#print axioms Ghost.BlockGas.receiptSum
#print axioms Ghost.BlockGas.entries
#print axioms Ghost.BlockGas.lastGas
#print axioms Ghost.BlockGas.fitsAppend
#print axioms Ghost.BlockGas.readAt
#print axioms Ghost.BlockGas.everyReceipt
