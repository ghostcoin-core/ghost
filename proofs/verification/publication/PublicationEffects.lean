import Publication

namespace Ghost.Publication

def reorgMessages (x : Input) :=
  notify flushLimit .dropped [] x.oldChain.reverse ++ notify flushLimit .replayed [] x.prior.reverse

theorem threshold : flushLimit = 512 := rfl

theorem replayOrder (x : Input) :
    writes (reorgActions x) = x.prior.reverse.map Segment.block ∧
    messages (reorgActions x) = reorgMessages x ∧
    evictions (reorgActions x) = [] := by
  simp [writes, reorgActions, messages, reorgMessages, evictions, List.filterMap_map, Function.comp_def]

theorem displacedOrder (x : Input) :
    (reorgMessages x).filterMap displaced = x.oldChain.reverse.map Segment.block := by
  simp [reorgMessages, droppedOrder, noReplaySide]

theorem reorganizedLogs (x : Input) :
    (reorgMessages x).flatMap contents =
      x.oldChain.reverse.flatMap Segment.logs ++ x.prior.reverse.flatMap Segment.logs := by
  simp [reorgMessages, logsInOrder]

theorem sendEffects (ms : List Message) :
    messages (ms.map Action.send) = ms ∧ writes (ms.map Action.send) = [] ∧
      evictions (ms.map Action.send) = [] := by
  simp [messages, writes, evictions, List.filterMap_map, Function.comp_def]

theorem messagesAppend (as bs : List Action) : messages (as ++ bs) = messages as ++ messages bs := by
  simp [messages]

theorem writesAppend (as bs : List Action) : writes (as ++ bs) = writes as ++ writes bs := by
  simp [writes]

theorem evictionsAppend (as bs : List Action) : evictions (as ++ bs) = evictions as ++ evictions bs := by
  simp [evictions]

theorem switchEffects (x : Input) :
    messages (switchActions x) = (if x.parent = x.current then [] else reorgMessages x) ∧
    writes (switchActions x) = (if x.parent = x.current then [] else x.prior.reverse.map Segment.block) ∧
    evictions (switchActions x) = [] := by
  by_cases h : x.parent = x.current
  · simp [switchActions, h, messages, writes, evictions]
  · have eq : switchActions x = [Action.reorg x.current x.block] ++ reorgActions x := by
      simp [switchActions, h]
    rw [eq, messagesAppend, writesAppend, evictionsAppend, (replayOrder x).1, (replayOrder x).2.1,
        (replayOrder x).2.2]
    simp [h, messages, writes, evictions]

theorem canonicalSends (x : Input) (ok : canonical x) :
    messages (writeBlockAndSetHead x).actions =
      (if x.parent = x.current then [] else reorgMessages x) ++ canonicalMessages x := by
  rw [canonicalOrder x ok]
  simp only [messagesAppend, (switchEffects x).1, (sendEffects (canonicalMessages x)).1]
  simp [started, messages]

theorem canonicalWrites (x : Input) (ok : canonical x) :
    writes (writeBlockAndSetHead x).actions =
      (if x.parent = x.current then [] else x.prior.reverse.map Segment.block) ++ [x.block] := by
  rw [canonicalOrder x ok]
  simp only [writesAppend, (switchEffects x).2.1, (sendEffects (canonicalMessages x)).2.1]
  simp [started, writes]

theorem sideEffects (x : Input) (ok : side x) :
    writes (writeBlockAndSetHead x).actions = [] ∧
    evictions (writeBlockAndSetHead x).actions = [x.hash] ∧
    messages (writeBlockAndSetHead x).actions = [.side x.block] := by
  rw [sideOrder x ok]
  simp [started, messages, writes, evictions]

theorem publicEffects (x : Input) :
    let publicResult := WriteBlockAndSetHead true x
    let heldResult := writeBlockAndSetHead x
    messages publicResult.actions = messages heldResult.actions ∧
    writes publicResult.actions = writes heldResult.actions ∧
    evictions publicResult.actions = evictions heldResult.actions := by
  simp [lockedOrder, withUnlock, messages, writes, evictions]

theorem evictionRule (x : Input) :
    let r := writeBlockAndSetHead x
    evictions r.actions = if r.error.isSome then [] else [x.hash] := by
  by_cases c : canonical x
  · simp only [canonicalOrder x c, evictionsAppend, (switchEffects x).2.2,
      (sendEffects (canonicalMessages x)).2.2]
    simp [started, evictions]
  by_cases s : side x
  · simp [sideOrder x s, started, evictions]
  have bad := failedQuiet x c s
  simp [bad.2.2.2.1, Option.isSome_iff_ne_none.mpr bad.2.1]

theorem noPublicationOnError (acquired : Bool) (x : Input)
    (failed : (WriteBlockAndSetHead acquired x).error ≠ none) :
    let r := WriteBlockAndSetHead acquired x
    r.status = .non ∧ messages r.actions = [] ∧ writes r.actions = [] ∧ evictions r.actions = [] := by
  cases acquired with
  | false => simp [stopped, messages, writes, evictions]
  | true =>
    have bad : ¬ (canonical x ∨ side x) := fun ok => failed ((publicSuccessIff true x).mpr ⟨rfl,ok⟩)
    obtain ⟨status, _, w, e, m⟩ := failedQuiet x (fun c => bad (.inl c)) (fun s => bad (.inr s))
    have effects := publicEffects x
    exact ⟨status, effects.1.trans m, effects.2.1.trans w, effects.2.2.trans e⟩

theorem reorgCalledIff (x : Input) :
    .reorg x.current x.block ∈ (writeBlockAndSetHead x).actions ↔
      ready x ∧ x.selected = true ∧ x.parent ≠ x.current := by
  cases w : x.writeError with
  | some e => simp [writeFailure x e w, ready, w]
  | none =>
    cases c : x.choiceError with
    | some e => simp [selectionFailure x e w c, ready, c, started]
    | none =>
      have ok : ready x := ⟨w,c⟩
      cases p : x.selected with
      | false => simp [sideOrder x ⟨ok,p⟩, started]
      | true =>
        by_cases direct : x.parent = x.current
        · simp [canonicalOrder x ⟨ok,p,.inl direct⟩, direct, switchActions, started]
        cases r : x.reorgError with
        | some e => simp [reorgFailure x e ok p direct r, started, direct, ok]
        | none => simp [canonicalOrder x ⟨ok,p,.inr r⟩, direct, switchActions, started, ok]

def mainFeed : Message → Bool
  | .chain _ _ _ | .head _ => true
  | _ => false

theorem reorgFeedAbsent (p : Phase) (bs : List Segment) :
    (notify flushLimit p [] bs).filter mainFeed = [] := by
  rw [List.filter_eq_nil_iff]
  intro m mem
  have valid := noEmptyBatches flushLimit p [] bs m mem
  cases m <;> simp_all [admissible, mainFeed]

-- A chain publication carries the exact block, hash and log list. The
-- optional head notice occurs once, even when earlier blocks are replayed.
theorem canonicalFeedOnly (x : Input) :
    (messages (writeBlockAndSetHead x).actions).filter mainFeed =
      if (writeBlockAndSetHead x).status = .canonical then
        .chain x.block x.hash x.logs :: (if x.emitHeadEvent then [Message.head x.block] else [])
      else [] := by
  by_cases c : canonical x
  · rw [canonicalSends x c, if_pos ((canonicalIff x).mpr c)]
    cases h : x.emitHeadEvent <;> cases l : x.logs <;> by_cases d : x.parent = x.current <;>
      simp [h, l, d, canonicalMessages, mainFeed, reorgMessages, reorgFeedAbsent]
  rw [if_neg (fun h => c ((canonicalIff x).mp h))]
  by_cases s : side x
  · simp [(sideEffects x s).2.2, mainFeed]
  · simp [(failedQuiet x c s).2.2.2.2]

theorem finalWrite (x : Input) :
    (writes (writeBlockAndSetHead x).actions).getLast? =
      if (writeBlockAndSetHead x).status = .canonical then some x.block else none := by
  by_cases c : canonical x
  · rw [canonicalWrites x c, if_pos ((canonicalIff x).mpr c)]
    simp
  rw [if_neg (fun h => c ((canonicalIff x).mp h))]
  by_cases s : side x
  · simp [(sideEffects x s).1]
  · simp [(failedQuiet x c s).2.2.1]

#print axioms reorgCalledIff
#print axioms reorgFeedAbsent
#print axioms canonicalFeedOnly
#print axioms finalWrite

#print axioms threshold
#print axioms replayOrder
#print axioms displacedOrder
#print axioms reorganizedLogs
#print axioms sendEffects
#print axioms messagesAppend
#print axioms writesAppend
#print axioms evictionsAppend
#print axioms switchEffects
#print axioms canonicalSends
#print axioms canonicalWrites
#print axioms sideEffects
#print axioms publicEffects
#print axioms evictionRule
#print axioms noPublicationOnError

end Ghost.Publication
