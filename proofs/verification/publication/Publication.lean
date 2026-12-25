import PublicationLayout
import ReorgEvents

namespace Ghost.Publication

def ready (x : Input) := x.writeError = none ∧ x.choiceError = none

def canonical (x : Input) :=
  ready x ∧ x.selected = true ∧ (x.parent = x.current ∨ x.reorgError = none)

def side (x : Input) := ready x ∧ x.selected = false

def started (x : Input) : List Action :=
  [.store x.block, .current x.current, .select x.current x.hash]

def switchActions (x : Input) : List Action :=
  if x.parent = x.current then [] else .reorg x.current x.block :: reorgActions x

def canonicalMessages (x : Input) : List Message :=
  .chain x.block x.hash x.logs ::
    ((if x.logs = [] then [] else [Message.logs x.logs]) ++
     (if x.emitHeadEvent then [Message.head x.block] else []))

theorem statusCodes : statusCode .non = 0 ∧ statusCode .canonical = 1 ∧ statusCode .side = 2 := by
  decide

theorem writeFailure (x : Input) (e : Nat) (failed : x.writeError = some e) :
    writeBlockAndSetHead x = ⟨.non, some (.write e), [.store x.block]⟩ := by
  simp [writeBlockAndSetHead, failed, attempt]

theorem selectionFailure (x : Input) (e : Nat) (stored : x.writeError = none)
    (failed : x.choiceError = some e) :
    writeBlockAndSetHead x = ⟨.non, some (.choice e), started x⟩ := by
  simp [writeBlockAndSetHead, stored, failed, attempt, prepend, started]

theorem reorgFailure (x : Input) (e : Nat) (ok : ready x) (pick : x.selected = true)
    (fork : x.parent ≠ x.current) (failed : x.reorgError = some e) :
    writeBlockAndSetHead x = ⟨.non, some (.reorg e), started x ++ [Action.reorg x.current x.block]⟩ := by
  simp [writeBlockAndSetHead, ok.1, ok.2, selectedResult, pick, fork, failed, attempt, prepend, started]

theorem canonicalOrder (x : Input) (ok : canonical x) :
    writeBlockAndSetHead x =
      ⟨.canonical, none, started x ++ switchActions x ++
        [Action.mark .canonical, .writeHead x.block, .evict x.hash] ++
        (canonicalMessages x).map Action.send⟩ := by
  rcases ok with ⟨⟨w,c⟩,pick,success⟩
  by_cases direct : x.parent = x.current
  · cases h : x.emitHeadEvent <;> cases l : x.logs <;>
      simp [writeBlockAndSetHead, selectedResult, finish, attempt, prepend, started, switchActions,
        canonicalMessages, w, c, pick, direct, h, l]
  · have reorg := success.resolve_left direct
    cases h : x.emitHeadEvent <;> cases l : x.logs <;>
      simp [writeBlockAndSetHead, selectedResult, finish, attempt, prepend, started, switchActions,
        canonicalMessages, w, c, pick, direct, reorg, h, l]

theorem sideOrder (x : Input) (ok : side x) :
    writeBlockAndSetHead x = ⟨.side, none, started x ++
      [Action.mark .side, .evict x.hash, .send (.side x.block)]⟩ := by
  simp [writeBlockAndSetHead, selectedResult, finish, attempt, prepend, started,
    ok.1.1, ok.1.2, ok.2]

-- Every normally returning execution has exactly one success status or stops
-- at the first failed call. Later observations impose no preconditions.
theorem failedOrder (x : Input) (notCanon : ¬ canonical x) (notSide : ¬ side x) :
    (∃ e, writeBlockAndSetHead x = ⟨.non, some (.write e), [.store x.block]⟩) ∨
    (∃ e, writeBlockAndSetHead x = ⟨.non, some (.choice e), started x⟩) ∨
    (∃ e, writeBlockAndSetHead x =
      ⟨.non, some (.reorg e), started x ++ [Action.reorg x.current x.block]⟩) := by
  cases w : x.writeError with
  | some e => exact .inl ⟨e, writeFailure x e w⟩
  | none =>
    cases c : x.choiceError with
    | some e => exact .inr (.inl ⟨e, selectionFailure x e w c⟩)
    | none =>
      have ok : ready x := ⟨w, c⟩
      cases pick : x.selected with
      | false => exact False.elim (notSide ⟨ok, pick⟩)
      | true =>
        have fork : x.parent ≠ x.current := fun h => notCanon ⟨ok, pick, .inl h⟩
        cases h : x.reorgError with
        | none => exact False.elim (notCanon ⟨ok, pick, .inr h⟩)
        | some e => exact .inr (.inr ⟨e, reorgFailure x e ok pick fork h⟩)

theorem failedQuiet (x : Input) (nc : ¬ canonical x) (ns : ¬ side x) :
    let r := writeBlockAndSetHead x
    r.status = .non ∧ r.error ≠ none ∧ writes r.actions = [] ∧
      evictions r.actions = [] ∧ messages r.actions = [] := by
  rcases failedOrder x nc ns with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
    simp [h, started, writes, evictions, messages]

theorem canonicalIff (x : Input) :
    (writeBlockAndSetHead x).status = .canonical ↔ canonical x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro nc
    by_cases s : side x
    · simp [sideOrder x s] at h
    · rw [(failedQuiet x nc s).1] at h
      contradiction
  · intro c
    rw [canonicalOrder x c]

theorem sideIff (x : Input) :
    (writeBlockAndSetHead x).status = .side ↔ side x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro ns
    by_cases c : canonical x
    · simp [canonicalOrder x c] at h
    · rw [(failedQuiet x c ns).1] at h
      contradiction
  · intro s
    rw [sideOrder x s]

theorem successIff (x : Input) :
    (writeBlockAndSetHead x).error = none ↔ canonical x ∨ side x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    exact (failedQuiet x (fun c => bad (.inl c)) (fun s => bad (.inr s))).2.1 h
  · rintro (c | s)
    · rw [canonicalOrder x c]
    · rw [sideOrder x s]

theorem stopped (x : Input) :
    WriteBlockAndSetHead false x = ⟨.non, some .stopped, [.tryLock]⟩ := rfl

theorem lockedOrder (x : Input) :
    WriteBlockAndSetHead true x = withUnlock (writeBlockAndSetHead x) := rfl

theorem publicCanonicalIff (acquired : Bool) (x : Input) :
    (WriteBlockAndSetHead acquired x).status = .canonical ↔ acquired = true ∧ canonical x := by
  cases acquired <;> simp [WriteBlockAndSetHead, withUnlock, canonicalIff]

theorem publicSideIff (acquired : Bool) (x : Input) :
    (WriteBlockAndSetHead acquired x).status = .side ↔ acquired = true ∧ side x := by
  cases acquired <;> simp [WriteBlockAndSetHead, withUnlock, sideIff]

theorem publicSuccessIff (acquired : Bool) (x : Input) :
    (WriteBlockAndSetHead acquired x).error = none ↔ acquired = true ∧ (canonical x ∨ side x) := by
  cases acquired <;> simp [WriteBlockAndSetHead, withUnlock, successIff]

#print axioms statusCodes
#print axioms writeFailure
#print axioms selectionFailure
#print axioms reorgFailure
#print axioms canonicalOrder
#print axioms sideOrder
#print axioms failedOrder
#print axioms failedQuiet
#print axioms canonicalIff
#print axioms sideIff
#print axioms successIff
#print axioms stopped
#print axioms lockedOrder
#print axioms publicCanonicalIff
#print axioms publicSideIff
#print axioms publicSuccessIff

end Ghost.Publication
