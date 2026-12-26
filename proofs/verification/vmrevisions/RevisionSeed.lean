import RevisionCursors

namespace Ghost.VMRevisions

open Ghost.VMFlow (Program World start view Mirror contract)
open Ghost.VMStateful (Request Run Trial Agrees Local initialSlots)
open Ghost.VMShared (base passiveAccount senderDiff)
open Ghost.VMCalls (copyRun)
open Ghost.Rollback (Reference Account project validStart applyEdit change accountEdit record put)
open Ghost.VMFlow (addressLabel)

variable {t : Trial} {tr : Run} {d : Request} {budget : Nat}

structure Prepared (d : Request) (budget : Nat) (r : Reference) : Prop where
  valid : Rollback.Valid r
  parent : Mirror d.p d.a base (start d.p budget).world (view r)
  target : Local d.child d.b passiveAccount (initialSlots d) (view r)

theorem seedValid (t : Trial) : Rollback.Valid (seed t) :=
  (VMCalls.nestedScopes (original t) (validStart _ _) (prelude t)).valid

theorem prefixEntries (t : Trial) :
    (seed t).current.entries =
      [.balanceChange (addressLabel 21) 4000101,.nonceChange (addressLabel 21) 0] ∧
    (seed t).current.ledger.dirties (addressLabel 21) = 2 ∧
    (view (seed t)).objects (addressLabel 21) =
      some {balance := 4000101 - GasFees.prepay t.offer,nonce := 1} := by
  simp only [seed,copyRun,prelude,original,applyEdit,change,accountEdit,view,initial,
    Rollback.View.set,record,put,↓reduceIte,Option.map_some]
  exact ⟨rfl,rfl,trivial⟩

theorem preserved (t : Trial) {a : Nat} (distinct : a ≠ addressLabel 21) :
    (view (seed t)).objects a = (initial t).objects a := by
  have present : (initial t).objects (addressLabel 21) = some {balance := 4000101} := by
    simp only [initial,↓reduceIte]
  simp only [seed,copyRun,prelude,original,applyEdit,change,accountEdit,view,present,
    Rollback.View.set,record,put,↓reduceIte,Option.map_some,distinct]

theorem initialParent (t : Trial) :
    Mirror t.program (addressLabel 22) base (start t.program t.gas).world (view (seed t)) := by
  refine ⟨?_,?_,fun _ => rfl,rfl,rfl,rfl,fun _ => rfl⟩
  · rw [preserved t (Ne.symm senderDiff)]
    simp only [initial,if_neg (Ne.symm senderDiff),↓reduceIte]
  · intro k
    change (initial t).slots (addressLabel 22,k) = _
    simp only [initial,↓reduceIte,start]

theorem initialChild (t : Trial) :
    Local (passive t) 0x1031 passiveAccount (untouched t) (view (seed t)) := by
  refine ⟨?_,fun _ => rfl,fun _ => rfl⟩
  rw [preserved t (by decide : 0x1031 ≠ addressLabel 21)]
  rfl

theorem targetAddress (accepted : Agrees t tr) : (t.request tr).b = 0x1031 := by
  have fixed : (t.request tr).p.peers = [(0x1031,{balance := 41,code := t.guest})] := rfl
  have seen := accepted.execution.route.existsPeer
  rw [fixed] at seen
  by_cases same : (t.request tr).b = 0x1031
  · exact same
  have no : ((t.request tr).b == 0x1031) = false := by simpa using same
  simp [List.lookup,no] at seen

theorem prepare (d : Request) (t : Trial) (program : d.p = t.program)
    (storage : d.storage = t.target) (address : d.b = 0x1031) :
    Prepared d t.gas (seed t) := by
  refine ⟨seedValid t,?_,?_⟩
  · rw [Request.a,program]
    exact initialParent t
  · rw [address]
    have target := initialChild t
    refine ⟨?_,?_,?_⟩
    · rw [target.storage]
      simp only [Request.child,initialSlots,storage]
      rfl
    · rw [initialSlots,storage]
      exact target.warm
    · exact target.transit

theorem prepared (accepted : Agrees t tr) :
    Prepared (t.request tr) t.gas (seed t) :=
  prepare _ _ rfl rfl (targetAddress accepted)

end Ghost.VMRevisions

#print axioms Ghost.VMRevisions.seedValid
#print axioms Ghost.VMRevisions.prefixEntries
#print axioms Ghost.VMRevisions.preserved
#print axioms Ghost.VMRevisions.initialParent
#print axioms Ghost.VMRevisions.initialChild
#print axioms Ghost.VMRevisions.targetAddress
#print axioms Ghost.VMRevisions.prepare
#print axioms Ghost.VMRevisions.prepared
