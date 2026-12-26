import TotalGoRun

namespace Ghost.TotalWords

open Ghost.Escrow (Slot Request Book Valid enabled)
open Ghost.CodeProofs.Go

variable {s u : Slot} {rs : List Request} {b c : Book}

theorem postRoom (s : Slot) (r : Request) (b c : Book)
    (amount : r.amount s < limit) (fits : b.fits) (ok : ledger b (request s r) = some c) :
    r.amount s ≤ b.held ∧ b.incoming + r.returned < limit := by
  by_cases enough : r.amount s ≤ b.held
  · refine ⟨enough,?_⟩
    have low : b.incoming < limit := fits.1
    cases r with
    | pay x | debit _ _ x | close => simpa [Request.returned] using low
    | recommit x =>
      simp only [Request.amount] at enough amount
      simp only [Request.returned]
      apply Classical.byContradiction
      intro fail
      simp [request, ledger, ideal, Request.amount, fitsWords amount, enough, fail] at ok
  · simp [request, ledger, ideal, fitsWords amount, enough] at ok

theorem tracePosted (v : Valid s) (fits : b.fits)
    (trace : Escrow.Trace s rs u) (ok : ledger b (policySteps s rs) = some c) :
    Escrow.Ledger s b rs u c := by
  induction trace generalizing b with
  | done =>
    change some b = some c at ok
    cases ok
    exact .done _ _
  | @more s r rs u allowed _ ih =>
    rw [policySteps,ledgerAppend] at ok
    cases first : ledger b (request s r) with
    | none => simp [first] at ok
    | some d =>
      have fit := Nat.lt_trans (Escrow.noWrap v allowed).2.1 (by decide : 2^96 < limit)
      obtain ⟨enough,room⟩ := postRoom s r b d fit fits first
      rw [posted b s r enough fits.2.2 room] at ok
      have next : (Escrow.post b s r).fits :=
        ⟨room,fits.2.1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) fits.2.2⟩
      exact .more allowed enough room (ih (Escrow.preserved v allowed) next ok)

theorem ledgerIff (v : Valid s) (fits : b.fits) :
    Escrow.Ledger s b rs u c ↔
    Escrow.Trace s rs u ∧ ledger b (policySteps s rs) = some c :=
  ⟨fun h => ⟨Escrow.follows h,policyExecution fits h⟩,fun ⟨run,ok⟩ => tracePosted v fits run ok⟩

theorem jointResult (s : Slot) (v : Valid s) (a : Store) (rs : List Request)
    (g : GoEscrowSlot) (c : Book) :
    (guards s rs ∧ runEscrowTrace (fields s) (rs.map kind) = .ok g ∧
      ∃ t, execute a (policySteps s rs) = some t ∧ book t = c) ↔
    ∃ u, Escrow.Ledger s (book a) rs u c ∧ fields u = g := by
  rw [← and_assoc, fieldsTrace _ v, ← success]
  constructor
  · rintro ⟨⟨u,run,eq⟩,stored⟩
    exact ⟨u,(ledgerIff v (bookFits a)).mpr ⟨run,stored⟩,eq⟩
  · rintro ⟨u,h,eq⟩
    exact ⟨⟨u,Escrow.follows h,eq⟩,policyExecution (bookFits a) h⟩

#print axioms postRoom
#print axioms tracePosted
#print axioms ledgerIff
#print axioms jointResult

end Ghost.TotalWords
