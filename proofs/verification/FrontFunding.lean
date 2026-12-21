import Origin
import CashChain
import FrontMachine

namespace Ghost.Opening.Frontier

-- Take the exact path constructed from retained leaves at a boundary.
-- No independent membership path for the deposit is assumed.
theorem retainedFunding {K : Hash} {rows : List Row} {out : Tree} {after : Tape}
    {s : DepositBytes} {d : Deposit} {t : Terms}
    (request : s.request d) (report : s.report K d)
    (amount : d.value = t.value)
    (history : Runs K (treeDomain d.kind) firstTree (emptyTape K (treeDomain d.kind))
      rows out after)
    (entry : ⟨s.loc,s.recorded⟩ ∈ rows) :
    ∃ pre suf u a, ∃ path : Path, rows = pre ++ suf ∧
      Runs K (treeDomain d.kind) firstTree (emptyTape K (treeDomain d.kind)) pre u a ∧
      Runs K (treeDomain d.kind) u a suf out after ∧
      s.loc.tree = u.number ∧ s.loc.position < u.count ∧ Boundary u suf ∧
      recorded after s.loc = s.recorded ∧
      Sized path nodeDepth ∧ path.pos nodeDepth = s.loc.position ∧
      path.fold K (treeDomain d.kind) s.recorded nodeDepth = u.head K (treeDomain d.kind) ∧
      ∀ x : Use, d.kind = x.kind → MemberRows K x →
        x.path.pos nodeDepth = s.loc.position →
        x.packet.digest nodeRoot = u.head K (treeDomain d.kind) →
        PathBinding K (treeDomain x.kind) nodeDepth path x.path s.recorded (x.input.commitment K) →
        Agrees K (x.input.message K) (depositFields d.kind d.fp d.value) →
        Funded K t d.fp x s.loc path ∧
        K x.input.fp = d.fp ∧ x.input.value = t.locked x.kind ∧ x.gross = t.locked x.kind := by
  obtain ⟨pre,suf,u,a,split,_,early,late,number,index,limit,present,p,sized,position,root⟩ :=
    historicalPath (initialTape ..) history entry
  refine ⟨pre,suf,u,a,p,split,early,late,number,index,limit,present,sized,position,root,?_⟩
  intro x kind member aligned anchor binding fields
  have authenticated :
      p.fold K (treeDomain x.kind) s.recorded nodeDepth = x.packet.digest nodeRoot := by
    rw [anchor,←kind]
    exact root
  have funded := depositWitness request report amount kind member position aligned
    sized authenticated binding fields
  exact ⟨funded,fundedBudget funded⟩

end Ghost.Opening.Frontier

#print axioms Ghost.Opening.Frontier.retainedFunding
