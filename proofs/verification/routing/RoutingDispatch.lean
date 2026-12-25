import RoutingQueue

namespace Ghost.Routing

-- The switch runs after both known-block loops. In particular, pruned
-- wins over other matches still present at the switch.
def deferred (ctx : Context) (err : Err) : Bool :=
  (flags err).future || ((flags err).unknown && ctx.firstParentQueued)

theorem deferIff (ctx : Context) (err : Err) :
    deferred ctx err = true ↔ (flags err).future = true ∨
      ((flags err).unknown = true ∧ ctx.firstParentQueued = true) := by
  simp [deferred]

theorem prunedSide (ctx : Context) (i : Nat) (rows : List Row)
    (pruned : (flags (current rows)).pruned = true) (install : ctx.setHead = true) :
    dispatch ctx i rows = ⟨[.side i], .returned ctx.side⟩ := by
  simp [dispatch, pruned, install]

theorem prunedRecovery (ctx : Context) (i : Nat) (rows : List Row)
    (pruned : (flags (current rows)).pruned = true) (detached : ctx.setHead = false) :
    dispatch ctx i rows = ⟨[.recover i], .returned ⟨i, ctx.recovery⟩⟩ := by
  simp [dispatch, pruned, detached, emit, finish]

theorem futureQueue (ctx : Context) (i : Nat) (rows : List Row)
    (pruned : (flags (current rows)).pruned = false) (queueIt : deferred ctx (current rows) = true) :
    dispatch ctx i rows = queue .leading i rows := by
  unfold deferred at queueIt
  simp only [dispatch, pruned, Bool.false_eq_true, ↓reduceIte, queueIt]

theorem unknownWithParent (ctx : Context) (i : Nat) (rows : List Row)
    (pruned : (flags (current rows)).pruned = false)
    (unknown : (flags (current rows)).unknown = true) (waiting : ctx.firstParentQueued = true) :
    dispatch ctx i rows = queue .leading i rows :=
  futureQueue ctx i rows pruned ((deferIff ctx _).mpr (Or.inr ⟨unknown, waiting⟩))

theorem unrelatedError (ctx : Context) (i : Nat) (rows : List Row)
    (pruned : (flags (current rows)).pruned = false)
    (immediate : deferred ctx (current rows) = false)
    (failed : (current rows).isSome = true) (fresh : (flags (current rows)).known = false) :
    dispatch ctx i rows =
      ⟨[.remove i, .stats 0 (i + rows.length), .report i (current rows)],
        .returned ⟨i, current rows⟩⟩ := by
  unfold deferred at immediate
  simp only [dispatch, pruned, immediate, failed, fresh, Bool.not_false, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte]
  rfl

theorem knownReexecution (ctx : Context) (i : Nat) (rows : List Row)
    (pruned : (flags (current rows)).pruned = false)
    (immediate : deferred ctx (current rows) = false)
    (known : (flags (current rows)).known = true) :
    dispatch ctx i rows = ⟨[], .normal ⟨i, current rows⟩⟩ := by
  unfold deferred at immediate
  simp only [dispatch, pruned, immediate, known, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

theorem cleanHandoff (ctx : Context) (i : Nat) (rows : List Row)
    (ok : current rows = none) : dispatch ctx i rows = ⟨[], .normal ⟨i, none⟩⟩ := by
  rw [dispatch, ok]
  rfl

theorem queueReturns (mode : Mode) (i : Nat) (rows : List Row) :
    ∃ output, (queue mode i rows).exit = .returned output := by
  induction rows generalizing i with
  | nil => exact ⟨_, rfl⟩
  | cons b rows ih =>
    obtain ⟨out, h⟩ := ih (i + 1)
    rw [queue]
    split
    · rw [attempt]
      cases admission b.time <;> cases mode <;> simp [emit, finish, counted, h]
    · exact ⟨_, rfl⟩

theorem normalIff (ctx : Context) (i : Nat) (rows : List Row) :
    (dispatch ctx i rows).exit = .normal ⟨i, current rows⟩ ↔
      (flags (current rows)).pruned = false ∧ deferred ctx (current rows) = false ∧
      (current rows = none ∨ (flags (current rows)).known = true) := by
  obtain ⟨out, h⟩ := queueReturns .leading i rows
  unfold deferred
  rw [dispatch]
  split
  · split <;> simp_all [emit, finish]
  · split
    · simp_all; grind
    · cases err : current rows <;> cases known : (flags (current rows)).known <;> simp_all [emit, finish]

end Ghost.Routing

#print axioms Ghost.Routing.deferIff
#print axioms Ghost.Routing.prunedSide
#print axioms Ghost.Routing.prunedRecovery
#print axioms Ghost.Routing.futureQueue
#print axioms Ghost.Routing.unknownWithParent
#print axioms Ghost.Routing.unrelatedError
#print axioms Ghost.Routing.knownReexecution
#print axioms Ghost.Routing.cleanHandoff
#print axioms Ghost.Routing.queueReturns
#print axioms Ghost.Routing.normalIff
