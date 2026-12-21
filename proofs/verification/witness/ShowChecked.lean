import SelectedView

namespace Ghost.Witness

-- This models a completed public check with one fixed worker view. A
-- successful transaction and coin-tree check is an independent premise.
-- The confirmation count includes the block carrying the transaction.
def ready (s : Best.Store) (a : Best.Path) (p : Best.Inclusion) (sent : Nat) :=
  decide (p.network = chainId ∧ sent < p.position ∧
    Best.lookup s a p.position = some p.block ∧
    p.position + display ≤ Best.height s a + 1)

def showChecked (s : Best.Store) (a : Best.Path) (r : Report) (p : Best.Inclusion)
    (before after : Pair) (times : Id → Nat) (d now delay sent : Nat) (verified : Bool) :=
  screen s a r before times d now && ready s a p sent && verified &&
    screen s a r after times d (now+delay)

variable {s : Best.Store} {a b : Best.Path} {r : Report} {p q : Best.Inclusion}
  {before after : Pair} {times : Id → Nat} {d now delay sent : Nat} {verified : Bool}

theorem readyExact (link : Best.Linked s a) :
    ready s a p sent = true ↔ p.network = chainId ∧ sent < p.position ∧
      s.number p.block = p.position ∧ p.block ∈ a := by
  simp only [ready,decide_eq_true_eq,Best.indexed link,display]
  constructor
  · rintro ⟨net,prev,⟨pos,mem⟩,_⟩
    exact ⟨net,prev,pos,mem⟩
  · rintro ⟨net,prev,pos,mem⟩
    have lt := Best.belowTip link mem
    exact ⟨net,prev,⟨pos,mem⟩,by omega⟩

theorem checkedExact :
    showChecked s a r p before after times d now delay sent verified = true ↔
    screen s a r before times d now = true ∧ ready s a p sent = true ∧
    verified = true ∧ screen s a r after times d (now+delay) = true := by
  simp only [showChecked,Bool.and_eq_true,and_assoc]

theorem noReceiptAlone :
    showChecked s a r p before after times d now delay sent false = false := by
  simp [showChecked]

theorem bothTimes
    (ok : showChecked s a r p before after times d now delay sent verified = true) :
    agrees before.left before.right r.top r.tip = true ∧
    agrees after.left after.right r.top r.tip = true ∧
    checkTipWork (timeAt s r times d now) = true ∧
    checkTipWork (tick (timeAt s r times d now) delay) = true := by
  obtain ⟨initial,_,_,final⟩ := checkedExact.mp ok
  simp only [screen,Bool.and_eq_true] at initial final
  exact ⟨initial.1.2,final.1.2,initial.2,final.2⟩

theorem staleDuringCheck (old : times r.tip + maxAge < now+delay) :
    showChecked s a r p before after times d now delay sent verified = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have yes := (bothTimes ok).2.2.2
  have no := staleTip (x := tick (timeAt s r times d now) delay) old
  simp [no] at yes

theorem actualInclusion (link : Best.Linked s a)
    (ok : showChecked s a r p before after times d now delay sent verified = true) :
    verified = true ∧ sent < p.position ∧ p.network = chainId ∧
    p.block ∈ a ∧ Best.confirms s a p.block = some (r.top - p.position + 1) := by
  obtain ⟨screened,can,yes,_⟩ := checkedExact.mp ok
  obtain ⟨net,earlier,loc,mem⟩ := (readyExact link).mp can
  have top := (localTip screened).2.2.2.2.1
  exact ⟨yes,earlier,net,mem,(Best.confirmsIff link).mpr ⟨mem,by rw [loc,top]⟩⟩

theorem sameHeight (one : ready s a p sent = true)
    (two : ready s a q sent = true) (same : p.position = q.position) : p.block = q.block := by
  simp only [ready,decide_eq_true_eq] at one two
  exact Option.some.inj (one.2.2.1.symm.trans (by rw [same]; exact two.2.2.1))

theorem retired (link : Best.Linked s a) (other : Best.Linked s b)
    (shown : showChecked s a r p before after times d now delay sent verified = true)
    (cut : (Best.replacement s a b).keep ≤ p.position - s.start) :
    ready s b p sent = false ∧ Best.confirms s b p.block = none := by
  obtain ⟨_,_,atHeight,mem⟩ := (readyExact link).mp (checkedExact.mp shown).2.1
  obtain ⟨i,here⟩ := List.mem_iff_getElem?.mp mem
  have pos := link.number here
  have gone := Best.orphaned link other here (show (Best.replacement s a b).keep ≤ i by omega)
  exact ⟨Bool.eq_false_iff.mpr fun ok => gone ((readyExact other).mp ok).2.2.2,
    (Best.noConfirmation other).mpr gone⟩

theorem depthForUse (link : Best.Linked s a)
    (shown : showChecked s a r p before after times d now delay sent verified = true) :
    Best.settled s a chainId p = some true ↔ p.position+depth ≤ r.top := by
  obtain ⟨_,_,net,_,count⟩ := actualInclusion link shown
  have place := ((readyExact link).mp (checkedExact.mp shown).2.1).2.2.1
  rw [Best.twoAbove link,net,place,count,depth]
  simp only [true_and,Option.some.injEq]
  constructor
  · rintro ⟨_,_,_⟩
    omega
  · intro h
    exact ⟨_,by omega,rfl⟩

end Ghost.Witness

#print axioms Ghost.Witness.readyExact
#print axioms Ghost.Witness.checkedExact
#print axioms Ghost.Witness.noReceiptAlone
#print axioms Ghost.Witness.bothTimes
#print axioms Ghost.Witness.staleDuringCheck
#print axioms Ghost.Witness.actualInclusion
#print axioms Ghost.Witness.sameHeight
#print axioms Ghost.Witness.retired
#print axioms Ghost.Witness.depthForUse
