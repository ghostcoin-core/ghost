import TotalParsed
import TotalGoPolicy
import TotalCharge

namespace Ghost.TotalWords

open Ghost.Escrow (Slot Request Book Valid)
open Ghost.CodeProofs.Go

def routed (s : Slot) : List Request → List Posting
  | [] => []
  | r :: rs => operate s r ++ routed (Escrow.step s r) rs

theorem routeSequence (s : Slot) (rs : List Request) : routed s rs = policySteps s rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => rw [routed,policySteps,postedReserve,ih]

def feeBook (b : Book) (fee : Counter) : Book :=
  {b with outgoing := b.outgoing + value fee}

theorem chargedThenLocked (s : Slot) (a : Book) (out fee : Counter)
    (locked : s.locked = value out) :
    afterPolicy a out fee = Escrow.enter (feeBook a fee) s := by
  simp [afterPolicy, Escrow.enter, feeBook, locked]
  omega

/-- One positive policy reveal followed by consecutive operations on its
    slot. The caller supplies accepted non-accounting checks. The store
    in the final field is obtained by the projected postings in Go order. -/
structure PolicyHistory (a t : Store) (s : Slot) (rs : List Request) (g : GoEscrowSlot)
    (payload price : List Byte) (out fee : Counter) : Prop where
  amount : parse payload = some out
  cost : parse price = some fee
  gate : acceptsPolicy a out fee
  fit : Escrow.Fits s
  link : s.locked = value out
  start : go_OpenEscrowSlot s.locked = .ok (fields (Escrow.initial s))
  caller : guards (Escrow.initial s) rs
  slot : runEscrowTrace (fields (Escrow.initial s)) (rs.map kind) = .ok g
  store : execute a (revealPolicy out fee ++ routed (Escrow.initial s) rs) = some t

variable {a t : Store} {s : Slot} {rs : List Request} {g : GoEscrowSlot}
  {payload price : List Byte} {out fee : Counter}

theorem routeCovered (h : PolicyHistory a t s rs g payload price out fee) :
    (feeBook (book a) fee).outgoing + s.locked ≤ (book a).incoming := by
  have width := ((acceptedWire _ _).mp h.amount).1
  have feeWidth := ((acceptedWire _ _).mp h.cost).1
  have ok := (policyGate a out fee width feeWidth).mp h.gate
  rw [h.link]
  unfold feeBook
  simp only
  omega

theorem routeLedger (h : PolicyHistory a t s rs g payload price out fee) :
    ∃ u, Escrow.Ledger (Escrow.initial s) (Escrow.enter (feeBook (book a) fee) s)
      rs u (book t) ∧ fields u = g := by
  have width := ((acceptedWire _ _).mp h.amount).1
  have feeWidth := ((acceptedWire _ _).mp h.cost).1
  have valid := Escrow.opened ((slotStart s).mp h.start) h.fit
  obtain ⟨u,trace,eq⟩ := (fieldsTrace _ valid _ _).mp ⟨h.caller,h.slot⟩
  have disk := h.store
  rw [routeSequence,executeAppend] at disk
  cases found : execute a (revealPolicy out fee) with
  | none => simp [found] at disk
  | some mid =>
    rw [found] at disk
    have room : (book a).held + value out < limit := by
      have nz := ((slotStart s).mp h.start).1
      rw [h.link] at nz
      have cnt : ledger (book a) (opening (value out)) ≠ none := by
        intro fail
        have hOrd : revealPolicy out fee = opening (value out) ++ [.release fee] := by
          simp [revealPolicy, Nat.ne_of_gt nz, opening, wordsValue, openSlot]
        have bad : ledger (book a) (revealPolicy out fee) = none := by
          rw [hOrd,ledgerAppend,fail]
          rfl
        rw [← stop,found] at bad
        cases bad
      exact ((openIff _ _ (valueLt out)).mp cnt).2
    obtain ⟨m,h1,h2⟩ := storedPolicy a out fee width feeWidth h.gate room
    rw [found] at h1
    cases h1
    have ok := (success mid _ _).mpr ⟨t,disk,rfl⟩
    have ledgerRun := tracePosted valid (bookFits mid) trace ok
    rw [h2,chargedThenLocked s _ out fee h.link] at ledgerRun
    exact ⟨u,ledgerRun,eq⟩

#print axioms routeSequence
#print axioms chargedThenLocked
#print axioms routeCovered
#print axioms routeLedger

end Ghost.TotalWords
