import AncestorSide

namespace Ghost.Ancestors
open Ghost.Routing

def initial (i : Nat) (b : Candidate) : Cursor :=
  ⟨i, none, b.link.block.key, b.link.block.key⟩

def marked (b : Candidate) : Candidate :=
  { b with err := some (.supplied 0 { pruned := true }) }

theorem forkError (src : Sources) (c : Cursor) (failed : (src.fork c.last).err.isSome = true) :
    choose src c = ⟨[.fork c.last], ⟨c.index, (src.fork c.last).err⟩⟩ := by
  simp [choose, failed, log]

theorem noReorg (src : Sources) (c : Cursor) (stay : src.fork c.last = ⟨false, none⟩) :
    choose src c = ⟨[.fork c.last], ⟨c.index, none⟩⟩ := by
  simp [choose, stay, log]

theorem reorgAtPrevious (src : Sources) (c : Cursor) (change : src.fork c.last = ⟨true, none⟩) :
    choose src c = log [.fork c.last] (rebuild src.submit c.index (src.headers c.previous)) := by
  simp [choose, change]

theorem sideFailure (src : Sources) (i : Nat) (b : Candidate) (rest : List Candidate)
    (err : Answer) (failed : (scan src.head (initial i b) (marked b :: rest)).out = .fail err) :
    side src i b rest = ⟨(scan src.head (initial i b) (marked b :: rest)).actions, err⟩ := by
  unfold marked initial at *
  simp [side, failed, log]

theorem sideDecision (src : Sources) (i : Nat) (b : Candidate) (rest : List Candidate)
    (pre tail : List Candidate) (inputs : marked b :: rest = pre ++ tail)
    (accepted : ∀ x ∈ pre, Accept src.head x)
    (boundary : ∀ x xs, tail = x :: xs → (flags x.err).pruned = false) :
    side src i b rest =
      log (records src.head (initial i b) pre) (choose src (after src.head (initial i b) pre)) := by
  have run : scan src.head (initial i b) (marked b :: rest) =
      ⟨records src.head (initial i b) pre, .ready (after src.head (initial i b) pre)⟩ := by
    rw [inputs]
    cases tail with
    | nil =>
      rw [scanPrefix _ _ _ _ accepted, scan]
      simp [log]
    | cons x xs => exact atFirstOther _ _ _ _ _ accepted (boundary x xs rfl)
  unfold marked initial at *
  simp [side, run]

-- Feed the helper outcomes back into the routing switch. The endpoint
-- hash from detached recovery belongs to the trace, but the caller returns
-- the iterator index together with the recovery error.
def rowOf (b : Candidate) : Row := { err := b.err }

def context (ctx : Context) (src : Sources) (i : Nat) (b : Candidate)
    (rest : List Candidate) : Context :=
  { ctx with side := (side src i b rest).out
             recovery := (recover b.link (src.blocks b.link.block.key)).out.err }

def route (ctx : Context) (src : Sources) (i : Nat) (b : Candidate)
    (rest : List Candidate) : Result :=
  dispatch (context ctx src i b rest) i (rowOf b :: rest.map rowOf)

theorem routedSide (ctx : Context) (src : Sources) (i : Nat) (b : Candidate)
    (rest : List Candidate) (pruned : (flags b.err).pruned = true) (install : ctx.setHead = true) :
    route ctx src i b rest = ⟨[.side i], .returned (side src i b rest).out⟩ :=
  prunedSide (context ctx src i b rest) i (rowOf b :: rest.map rowOf) pruned install

theorem routedRecovery (ctx : Context) (src : Sources) (i : Nat) (b : Candidate)
    (rest : List Candidate) (pruned : (flags b.err).pruned = true) (detached : ctx.setHead = false) :
    route ctx src i b rest =
      ⟨[.recover i], .returned ⟨i, (recover b.link (src.blocks b.link.block.key)).out.err⟩⟩ :=
  prunedRecovery (context ctx src i b rest) i (rowOf b :: rest.map rowOf) pruned detached

theorem afterKnownPrefix (ctx : Context) (src : Sources) (pre : List Row)
    (b : Candidate) (rest : List Candidate) (known : ∀ x ∈ pre, Ignored x)
    (entered : skip (current (pre ++ rowOf b :: rest.map rowOf)) ctx.enter = true)
    (fresh : (flags b.err).known = false) :
    start (context ctx src pre.length b rest) (pre ++ rowOf b :: rest.map rowOf) =
      Routing.emit (ignores 0 pre.length) (route ctx src pre.length b rest) := by
  apply knownToDispatch (context ctx src pre.length b rest) _ _ _ entered known <;> simp [rowOf, skip, fresh]

theorem routedReplay (ctx : Context) (src : Sources) (i : Nat) (b : Candidate)
    (rest : List Candidate) (pruned : (flags b.err).pruned = true) (detached : ctx.setHead = false)
    (pre : List Link) (anchor : Link) (older : List Link)
    (path : src.blocks b.link.block.key = pre ++ anchor :: older)
    (cold : ∀ x ∈ b.link :: pre, Through .blocks x) (ready : Anchor anchor)
    (passed : ∀ x ∈ b.link :: pre, Done x) :
    route ctx src i b rest = ⟨[.recover i], .returned ⟨i, none⟩⟩ ∧
      (recover b.link (src.blocks b.link.block.key)).actions =
        checks .blocks (b.link :: pre) ++ access anchor ++
          (singletonCalls pre.reverse ++ [.submit [b.link.block.key] false false]) := by
  rw [routedRecovery _ _ _ _ _ pruned detached, path, anchoredReplay _ _ _ _ cold ready passed]
  exact ⟨rfl, rfl⟩

end Ghost.Ancestors

#print axioms Ghost.Ancestors.forkError
#print axioms Ghost.Ancestors.noReorg
#print axioms Ghost.Ancestors.reorgAtPrevious
#print axioms Ghost.Ancestors.sideFailure
#print axioms Ghost.Ancestors.sideDecision
#print axioms Ghost.Ancestors.routedSide
#print axioms Ghost.Ancestors.routedRecovery
#print axioms Ghost.Ancestors.afterKnownPrefix
#print axioms Ghost.Ancestors.routedReplay
