import ImportGate
import Publication

namespace Ghost.Import

-- The ordinary batch loop sends the head notification after processing
-- the batch. Its inner call always disables an immediate head event.
def forward (x : Publication.Input) (out : Processor.Output) : Publication.Input :=
  {x with logs := out.logs, emitHeadEvent := false}

def published (c : Candidate) (x : Publication.Input) : Option Publication.Outcome :=
  match nodeImport c with
  | .write true out => some (Publication.writeBlockAndSetHead (forward x out))
  | _ => none

theorem publishIff (c : Candidate) (x : Publication.Input) (result : Publication.Outcome) :
    published c x = some result ↔
    accepted c ∧ c.setHead = true ∧
    result = Publication.writeBlockAndSetHead (forward x (expected c)) := by
  constructor
  · unfold published
    cases h : nodeImport c with
    | stop => simp
    | write head out =>
      obtain ⟨a, rfl, rfl⟩ := (writeIff _ _ _).mp h
      cases hs : c.setHead <;> simp [a, eq_comm]
  · rintro ⟨ok, choice, rfl⟩
    have h := (writeIff c true (expected c)).mpr ⟨ok,choice.symm,rfl⟩
    rw [published, h]

theorem publishOnly (c : Candidate) (x : Publication.Input) :
    published c x = none ↔ ¬accepted c ∨ c.setHead = false := by
  have h : (∃ r, published c x = some r) ↔ accepted c ∧ c.setHead = true := by
    simp [publishIff, exists_and_left]
  cases v : published c x <;> cases s : c.setHead <;> simp_all

theorem becomesCanonical (c : Candidate) (x : Publication.Input) :
    (∃ r, published c x = some r ∧ r.status = .canonical) ↔
    accepted c ∧ c.setHead = true ∧ Publication.canonical x := by
  constructor
  · rintro ⟨r, hr, status⟩
    obtain ⟨accept, head, rfl⟩ := (publishIff _ _ _).mp hr
    exact ⟨accept, head, (Publication.canonicalIff (forward x (expected c))).mp status⟩
  · rintro ⟨accept, head, canonical⟩
    exact ⟨_, (publishIff _ _ _).mpr ⟨accept, head, rfl⟩, (Publication.canonicalIff (forward x (expected c))).mpr canonical⟩

theorem becomesSide (c : Candidate) (x : Publication.Input) :
    (∃ r, published c x = some r ∧ r.status = .side) ↔
    accepted c ∧ c.setHead = true ∧ Publication.side x := by
  constructor
  · rintro ⟨r, hr, status⟩
    obtain ⟨accept, head, rfl⟩ := (publishIff _ _ _).mp hr
    exact ⟨accept, head, (Publication.sideIff (forward x (expected c))).mp status⟩
  · rintro ⟨accept, head, side⟩
    exact ⟨_, (publishIff _ _ _).mpr ⟨accept, head, rfl⟩, (Publication.sideIff (forward x (expected c))).mpr side⟩

theorem canonicalActions (c : Candidate) (x : Publication.Input)
    (accept : accepted c) (head : c.setHead = true) (canon : Publication.canonical x) :
    let y := forward x (expected c)
    published c x = some ⟨.canonical, none, Publication.started y ++
      Publication.switchActions y ++ [.mark .canonical, .writeHead x.block, .evict x.hash] ++
      (Publication.canonicalMessages y).map Publication.Action.send⟩ := by
  apply (publishIff _ _ _).mpr
  exact ⟨accept, head, (Publication.canonicalOrder (forward x (expected c)) canon).symm⟩

theorem emittedLogs (c : Candidate) (x : Publication.Input) :
    Publication.canonicalMessages (forward x (expected c)) =
      .chain x.block x.hash (expected c).logs ::
      (if (expected c).logs = [] then [] else [Publication.Message.logs (expected c).logs]) := by
  simp [Publication.canonicalMessages, forward]

theorem noPublishOnFailure (c : Candidate) (x : Publication.Input) (r : Publication.Outcome)
    (h : published c x = some r) (failed : r.error ≠ none) :
    r.status = .non ∧ Publication.writes r.actions = [] ∧
    Publication.evictions r.actions = [] ∧ Publication.messages r.actions = [] := by
  obtain ⟨_,_,rfl⟩ := (publishIff _ _ _).mp h
  have bad := mt (Publication.successIff _).mpr failed
  have info := Publication.failedQuiet _ (fun f => bad (.inl f)) (fun f => bad (.inr f))
  exact ⟨info.1,info.2.2⟩

end Ghost.Import

#print axioms Ghost.Import.publishIff
#print axioms Ghost.Import.publishOnly
#print axioms Ghost.Import.becomesCanonical
#print axioms Ghost.Import.becomesSide
#print axioms Ghost.Import.canonicalActions
#print axioms Ghost.Import.emittedLogs
#print axioms Ghost.Import.noPublishOnFailure
