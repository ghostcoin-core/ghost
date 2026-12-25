import ImportLayout

namespace Ghost.Import

def runnable (c : Candidate) : Prop :=
  c.stop = false ∧ c.banned = false ∧ c.opens = true

def accepted (c : Candidate) : Prop :=
  c.headerOK = true ∧ Validation.bodyValid c.body ∧ runnable c ∧
  Processor.withdrawalsAllowed c.settings ∧ Processor.guards c.settings c.txs ∧
  Processor.paired c.txs ∧ Validation.postValid (c.post (expected c)) (fields c)

theorem route (c : Candidate) (h : Bool) (out : Processor.Output) :
    nodeImport c = .write h out ↔
    c.inspect.error = none ∧ runnable c ∧ c.process.failure = none ∧
    Validation.validateState (c.post c.process.out) = none ∧ h = c.setHead ∧ out = c.process.out := by
  cases hi : c.inspect.error with
  | some why => simp [nodeImport, hi]
  | none =>
    by_cases ok : runnable c
    · obtain ⟨s, b, p⟩ := ok
      cases hp : c.process.failure with
      | some why => simp [nodeImport, hi, s, b, p, hp]
      | none =>
        cases hv : Validation.validateState (c.post c.process.out) <;>
          simp [nodeImport, hi, s, b, p, hp, hv, runnable, eq_comm]
    · cases s : c.stop <;> cases b : c.banned <;> cases p : c.opens <;>
        simp [runnable, s, b, p] at ok <;> simp [nodeImport, hi, s, b, p, runnable]

-- A request to write the block is equivalent to the conjunction of the
-- header and validator conditions and the declarative processor rules.
-- Both directions use the output reconstructed solely from the entries.
theorem writeIff (c : Candidate) (h : Bool) (out : Processor.Output) :
    nodeImport c = .write h out ↔ accepted c ∧ h = c.setHead ∧ out = expected c := by
  rw [route, inspectPasses]
  constructor
  · rintro ⟨⟨header, fieldsOK, body⟩, run, success, post, rfl, rfl⟩
    have ⟨w,g,p⟩ := (Processor.processIff c.settings c.txs).mp success
    have eq := (forwarded c success).1
    rw [eq] at post
    exact ⟨⟨header, body, run, w, g, p, (statePasses _ _).mp ⟨fieldsOK, post⟩⟩, rfl, eq⟩
  · rintro ⟨⟨header, body, run, w, g, p, post⟩, rfl, rfl⟩
    have success := (Processor.processIff c.settings c.txs).mpr ⟨w,g,p⟩
    have eq := (forwarded c success).1
    obtain ⟨fieldsOK, valid⟩ := (statePasses _ _).mpr post
    exact ⟨⟨header, fieldsOK, body⟩, run, success, by rw [eq]; exact valid, rfl, eq.symm⟩

theorem writeExists (c : Candidate) :
    (∃ h out, nodeImport c = .write h out) ↔ accepted c := by
  constructor
  · rintro ⟨h,out,e⟩
    exact ((writeIff c h out).mp e).1
  · intro h
    exact ⟨_,_,(writeIff _ _ _).mpr ⟨h,rfl,rfl⟩⟩

theorem noWrite (c : Candidate) :
    (∃ why, nodeImport c = .stop why) ↔ ¬accepted c := by
  rw [← writeExists]
  cases nodeImport c <;> simp

theorem receiptLink (c : Candidate) {h : Bool} {out : Processor.Output}
    (ok : nodeImport c = .write h out) :
    out.receipts.length = c.body.txs.length ∧ c.process.finalized = 1 ∧
    c.gas = out.gas ∧ c.bloom = c.bloomOf out.receipts ∧ c.receipts = c.rootOf out.receipts ∧
    c.policy = false ∧ c.stateRoot.1 = c.stateRoot.2 := by
  obtain ⟨_, _, p, _, _, rfl⟩ := (route c _ _).mp ok
  obtain ⟨e, fin, len⟩ := forwarded _ p
  obtain ⟨⟨_,_,_,_,_,_,post⟩,_,_⟩ := (writeIff _ _ _).mp ok
  obtain ⟨gas, bloom, receipts, policy, _, root⟩ := post
  rw [e] at len ⊢
  exact ⟨len, fin, gas, bloom, receipts, policy, root⟩

theorem allTrees (c : Candidate) (active : c.london = true) {h : Bool} {out : Processor.Output}
    (ok : nodeImport c = .write h out) :
    c.roots.readError = false ∧ ∀ f, c.roots.remote f = some (c.roots.actual f) := by
  obtain ⟨⟨_,_,_,_,_,_,⟨_,_,_,_,trees,_⟩⟩,_,_⟩ := (writeIff _ _ _).mp ok
  simpa only [fields, active, if_true, Validation.complete] using trees

theorem noEarlyTrees (c : Candidate) (inactive : c.london = false) {h : Bool} {out : Processor.Output}
    (ok : nodeImport c = .write h out) : Validation.absent c.roots := by
  obtain ⟨⟨_,_,_,_,_,_,⟨_,_,_,_,trees,_⟩⟩,_,_⟩ := (writeIff _ _ _).mp ok
  simpa [fields, inactive] using trees

theorem noProcessorOnRejection (c : Candidate) (e : Stop) (early : c.inspect.error = some e) :
    nodeImport c = .stop e := by
  simp [nodeImport, early]

theorem failedHandler (c : Candidate) (early : c.inspect.error = none) (run : runnable c)
    (why : Processor.Failure) (failed : c.process.failure = some why) :
    nodeImport c = .stop (.processor why) ∧ c.process.finalized = 0 ∧ c.process.out = {} := by
  obtain ⟨s,b,p⟩ := run
  have bad : c.process.failure ≠ none := by rw [failed]; simp
  have result := Processor.failureOutput c.settings .empty 0 {} c.txs bad
  exact ⟨by simp [nodeImport, early, s, b, p, failed], result.2, result.1⟩

theorem validationStops (c : Candidate) (early : c.inspect.error = none) (run : runnable c)
    (success : c.process.failure = none) (why : Validation.Fault)
    (failed : Validation.validateState (c.post c.process.out) = some why) :
    nodeImport c = .stop (.post why) := by
  obtain ⟨s,b,p⟩ := run
  simp [nodeImport, early, s, b, p, success, failed]

end Ghost.Import

#print axioms Ghost.Import.route
#print axioms Ghost.Import.writeIff
#print axioms Ghost.Import.writeExists
#print axioms Ghost.Import.noWrite
#print axioms Ghost.Import.receiptLink
#print axioms Ghost.Import.allTrees
#print axioms Ghost.Import.noEarlyTrees
#print axioms Ghost.Import.noProcessorOnRejection
#print axioms Ghost.Import.failedHandler
#print axioms Ghost.Import.validationStops
