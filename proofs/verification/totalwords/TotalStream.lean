import TotalReveals

namespace Ghost.TotalWords

def volume (rs : List Reveal) := (rs.map Reveal.amount).sum

def reserved (rs : List Reveal) := (rs.map Reveal.escrow).sum

def removed (rs : List Reveal) := (rs.map Reveal.charge).sum

/-- At each step use the hidden total read from the preceding writes. -/
inductive Process : Store → List Reveal → Store → Prop
  | done (s : Store) : Process s [] s
  | more {s t u : Store} {r : Reveal} {rs : List Reveal}
      (width : r.width) (gate : r.gate s) (writes : execute s r.program = some t)
      (later : Process t rs u) : Process s (r :: rs) u

variable {s t : Store} {rs : List Reveal}

theorem sufficient (safe : (book s).outgoing ≤ (book s).incoming)
    (cap : Escrow.value (book s) < limit) (width : ∀ r ∈ rs, r.width)
    (budget : volume rs ≤ (book s).incoming - (book s).outgoing) :
    ∃ t, Process s rs t := by
  induction rs generalizing s with
  | nil => exact ⟨s, .done s⟩
  | cons r rs ih =>
    have w := width r List.mem_cons_self
    simp only [volume, List.map_cons, List.sum_cons] at budget
    have gate := (revealGate s r w).mpr (by omega)
    obtain ⟨t,ok,eq,good,balance⟩ := fromSupply s r w gate cap
    have tail : volume rs ≤ (book t).incoming - (book t).outgoing := by
      simp only [eq, volume, charged]
      omega
    obtain ⟨u,h⟩ := ih good (by omega) (fun a ha => width a (List.mem_cons_of_mem r ha)) tail
    exact ⟨u,.more w gate ok h⟩

theorem balance (safe : (book s).outgoing ≤ (book s).incoming)
    (cap : Escrow.value (book s) < limit) (run : Process s rs t) :
    (book t).outgoing ≤ (book t).incoming ∧
    (book t).incoming = (book s).incoming ∧
    (book t).outgoing = (book s).outgoing + volume rs ∧
    (book t).held = (book s).held + reserved rs ∧
    Escrow.value (book t) + removed rs = Escrow.value (book s) := by
  induction run with
  | done => simp [volume, reserved, removed, safe]
  | @more s u t r rs width gate writes _ ih =>
    obtain ⟨a,ok,eq,good,x⟩ := fromSupply s r width gate cap
    rw [writes] at ok
    cases ok
    obtain ⟨last, incoming, outgoing, locked, amount⟩ := ih good (by omega)
    simp only [eq, charged] at incoming outgoing locked
    simp only [volume, reserved, removed, List.map_cons, List.sum_cons] at outgoing locked amount ⊢
    exact ⟨last, incoming, by omega, by omega, by omega⟩

theorem exactBudget (safe : (book s).outgoing ≤ (book s).incoming)
    (cap : Escrow.value (book s) < limit) (width : ∀ r ∈ rs, r.width) :
    (∃ t, Process s rs t) ↔ volume rs ≤ (book s).incoming - (book s).outgoing := by
  refine ⟨?_, sufficient safe cap width⟩
  rintro ⟨t, run⟩
  obtain ⟨le, incoming, outgoing, _⟩ := balance safe cap run
  omega

theorem exactDebit (s t : Store) (rs : List Reveal) (x : Counter)
    (start : hidden s = some x) (cap : Escrow.value (book s) < limit)
    (run : Process s rs t) :
    ∃ y, hidden t = some y ∧ value y + volume rs = value x ∧
      value (held t) = value (held s) + reserved rs := by
  have old := (hiddenBound s x start).1
  obtain ⟨safe,a,b,c,_⟩ := balance (by omega) cap run
  obtain ⟨y,done,h⟩ := hiddenCovered t safe
  rw [a,b] at h
  refine ⟨y,done,by omega,?_⟩
  rw [(totalsExact s).2.2, (totalsExact t).2.2, c]

theorem flattenWrites (run : Process s rs t) :
    execute s (rs.flatMap Reveal.program) = some t := by
  induction run with
  | done => rfl
  | more _ _ write _ ih =>
    rw [List.flatMap_cons, executeAppend, write]
    exact ih

theorem determined {u : Store} (left : Process s rs t) (right : Process s rs u) :
    t = u := Option.some.inj ((flattenWrites left).symm.trans (flattenWrites right))

#print axioms sufficient
#print axioms balance
#print axioms exactBudget
#print axioms exactDebit
#print axioms flattenWrites
#print axioms determined

end Ghost.TotalWords
