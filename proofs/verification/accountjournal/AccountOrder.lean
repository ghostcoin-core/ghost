import AccountTrials

namespace Ghost.AccountJournal

open Ghost.GasFees (Offer Usage Halt prepay returnValue reward)

-- Expand the procedure into the calls seen by a StateDB observer.
def program (s : DB) (payer to miner : Address) (o : Offer)
    (extra : List Op) (halt : Halt) (u : Usage) : List Command :=
  let paid := nodePrepaid s.current payer o
  [.write (.sub payer (prepay o)),
   .write (.nonce payer ((nonceAt s.current payer + 1) % gasWord)), .save] ++
    (nodeCallOps paid payer to o.value extra).map Command.write ++
    (if halt = .success then [] else [.restore s.nextId]) ++
    [.write (.add payer (returnValue o u)), .write (.add miner (reward o u))]

theorem runWrites (s : DB) (ops : List Op) (tail : List Command) :
    run nodeStep s (ops.map Command.write ++ tail) = run nodeStep (execute s ops) tail := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons,List.cons_append,run,nodeStep,Option.bind_some]
    exact ih _

theorem callProgram (s : DB) (payer to : Address) (amount : Nat) (extra : List Op)
    (halt : Halt) (tail : List Command) :
    run nodeStep s (.save :: (nodeCallOps s.current payer to amount extra).map Command.write ++
      ((if halt = .success then [] else [.restore s.nextId]) ++ tail)) =
    (nodeCall s payer to amount extra halt).bind (fun out => run nodeStep out tail) := by
  simp only [List.cons_append,run,nodeStep,Option.bind_some,runWrites,nodeCall]
  by_cases good : halt = .success <;> simp [good,run,nodeStep,nodeSnapshot]

theorem programExact (s : DB) (payer to miner : Address) (o : Offer)
    (extra : List Op) (halt : Halt) (left : Nat) (after : DB) (u : Usage)
    (done : nodeTransaction s payer to miner o extra halt left = some (after,u)) :
    run nodeStep s (program s payer to miner o extra halt u) = some after := by
  let start := {s with current := nodePrepaid s.current payer o}
  cases called : nodeCall start payer to o.value extra halt with
  | none => simp [nodeTransaction,show {s with current := nodePrepaid s.current payer o} = start from rfl,called] at done
  | some frame =>
    have eq : nonceAt (nodeWrite s.current (.sub payer (prepay o))) payer =
        nonceAt s.current payer := congrFun (congrArg Prod.fst (subInfo _ _ _)) payer
    have same : nodeWrite (nodeWrite s.current (.sub payer (prepay o)))
        (.nonce payer ((nonceAt s.current payer + 1) % gasWord)) = start.current := by
      simp [start,nodePrepaid,eq]
    simp only [nodeTransaction,show {s with current := nodePrepaid s.current payer o} = start from rfl,
      called] at done
    simp at done
    obtain ⟨rfl,rfl⟩ := done
    simp only [program,List.append_assoc,List.cons_append,List.nil_append]
    rw [run, nodeStep, Option.bind_some, run, nodeStep, Option.bind_some]
    simp only [same]
    change run nodeStep start (.save :: (nodeCallOps start.current payer to o.value extra).map
      Command.write ++ ((if halt = .success then [] else [.restore start.nextId]) ++ _)) = _
    rw [callProgram,called]
    rfl

end Ghost.AccountJournal

#print axioms Ghost.AccountJournal.runWrites
#print axioms Ghost.AccountJournal.callProgram
#print axioms Ghost.AccountJournal.programExact
