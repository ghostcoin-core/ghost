import ValueAgreements
import ValueJournal

namespace Ghost.ValueFlow

open Ghost.Opening (Holder)

structure Counts where
  payer : Nat
  payee : Nat
  miner : Nat
  incoming : Nat
  outgoing : Nat
  held : Nat
  deriving DecidableEq, Repr

structure Record where
  ops : List Op
  staged : Counts
  retained : Counts
  deriving DecidableEq, Repr

abbrev Bundle := Bool × List Op

def read (a b c : Holder) (v : View) : Counts :=
  ⟨v.balances a,v.balances b,v.balances c,v.pool.incoming,v.pool.outgoing,v.pool.held⟩

-- The retained state feeds the next row. A discarded group still has
-- to execute successfully and produce the correct staged observation.
def record {α : Type} (step : α → List Op → Option α) (see : α → Counts)
    (s : α) : List Bundle → Option (List Record)
  | [] => some []
  | (keep,ps) :: rest => do
    let t ← step s ps
    let u := if keep then t else s
    let rows ← record step see u rest
    return ⟨ps,see t,see u⟩ :: rows

theorem traceEquiv {m : Machine} {v : View} (h : observe m = v) (see : View → Counts)
    (inputs : List Bundle) {rows : List Record}
    (valid : record inspect see v inputs = some rows) :
    record run (see ∘ observe) m inputs = some rows := by
  induction inputs generalizing m v rows with
  | nil => exact valid
  | cons x xs ih =>
    obtain ⟨keep,ps⟩ := x
    rw [record] at valid ⊢
    cases step : inspect v ps with
    | none => simp [step] at valid
    | some w =>
      obtain ⟨t,done,ok⟩ := exactRun h step
      have same : observe (if keep then t else m) = if keep then w else v := by
        cases keep <;> simp [h,ok]
      cases more : record inspect see (if keep then w else v) xs with
      | none => simp [step,more] at valid
      | some tailRows =>
        have tail := ih same more
        simpa [step,more,done,ok,same,tail] using valid

theorem traceInputs {α : Type} (step : α → List Op → Option α) (see : α → Counts)
    (s : α) (inputs : List Bundle) {rows : List Record}
    (ok : record step see s inputs = some rows) :
    rows.map Record.ops = inputs.map Prod.snd := by
  induction inputs generalizing s rows with
  | nil => simp [record] at ok; simp [← ok]
  | cons x xs ih =>
    obtain ⟨keep,ps⟩ := x
    rw [record] at ok
    cases h : step s ps with
    | none => simp [h] at ok
    | some t =>
      cases rest : record step see (if keep then t else s) xs with
      | none => simp [h,rest] at ok
      | some more =>
        simp [h,rest] at ok
        simp [← ok,ih _ rest]

#print axioms traceEquiv
#print axioms traceInputs

end Ghost.ValueFlow
