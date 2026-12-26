import RevisionSeed

namespace Ghost.VMRevisions

open Ghost.VMFlow (view contract send)
open Ghost.VMStateful (Request Run Checked deliver otherWork initialSlots)
open Ghost.VMShared (base passiveAccount SingleCall)
open Ghost.VMCalls (save copyRun warm)
open Ghost.Rollback (Reference Account applyEdit change put record accountEdit)

variable {d : Request} {r : Reference} {tr : Run} {budget : Nat}

def warmCharge (d : Request) : List Rollback.Entry :=
  if d.b ∈ d.s.world.addresses then [] else [.accessListAddAccountChange d.b]

def balanceCharge (d : Request) : List Rollback.Entry :=
  if d.value = 0 then [] else [.balanceChange d.a base.balance,.balanceChange d.b passiveAccount.balance]

-- The target is warmed in the caller before the host snapshot. If the
-- access entry was already there, the associated append is skipped.
theorem access (checked : Checked d budget tr) (ready : Prepared d budget r) :
    (charged d r tr).current.entries =
      (copyRun (save r) tr.first.body).current.entries ++ warmCharge d := by
  have seen := checked.early.mirror (r := save r) ready.parent
  rw [checked.cut] at seen
  have warm := seen.addresses d.b
  unfold view at warm
  change (applyEdit _ (.address d.b)).entries = _
  by_cases prior : d.b ∈ d.s.world.addresses <;>
    simp [applyEdit,change,warm,warmCharge,prior,record]

theorem chargedAccounts (checked : Checked d budget tr) (ready : Prepared d budget r) :
    (view (charged d r tr)).objects d.a = some (contract d.p base d.s.world) ∧
    (view (charged d r tr)).objects d.b = some (contract d.child passiveAccount (initialSlots d)) := by
  have parent := checked.early.mirror (r := save r) ready.parent
  rw [checked.cut] at parent
  have peer := ready.target.preserve (otherWork (save r) checked.route.distinct checked.early.edits)
  unfold charged view
  rw [VMCalls.warmView]
  exact ⟨parent.storage,peer.storage⟩

theorem transferEntries (checked : Checked d budget tr) (ready : Prepared d budget r) :
    (entered d r tr).current.entries = (charged d r tr).current.entries ++ balanceCharge d := by
  obtain ⟨caller,peer⟩ := chargedAccounts checked ready
  unfold view at caller peer
  simp only [entered,deliver,balanceCharge]
  split
  · rw [List.append_nil]
    rfl
  · simp only [send,copyRun,save,applyEdit,change,accountEdit,caller,Option.map_some,record,
      Rollback.View.set,put,if_neg (Ne.symm checked.route.distinct),peer]
    rw [List.append_assoc]
    rfl

theorem transferOffset (checked : Checked d budget tr) (ready : Prepared d budget r) :
    let s := series d r tr
    s.entering.entries.length = s.charged.entries.length + (if d.value = 0 then 0 else 2) ∧
    (d.k = .static → s.entering.entries = s.charged.entries) := by
  simp only [series,state,snapshot,Rollback.project,transferEntries checked ready,List.length_map,List.length_append]
  constructor
  · unfold balanceCharge
    split <;> rfl
  · intro mode
    have zero : d.value = 0 := by rw [Request.value,mode]; rfl
    rw [balanceCharge,if_pos zero,List.append_nil]

theorem childSuffix (one : SingleCall tr) (d : Request) (r : Reference) :
    ∃ added, (attempt d r tr).current.entries = (entered d r tr).current.entries ++ added :=
  suffix _ one.child

theorem parentSuffix (one : SingleCall tr) (d : Request) (r : Reference) :
    ∃ added, (ending d r tr).current.entries = (back d r tr).current.entries ++ added :=
  suffix _ one.later

-- The full prepayment, nonce, parent edits and target access stay
-- outside a failed child. The transfers and child edits are removed.
theorem retainedPrefix (checked : Checked d budget tr) (ready : Prepared d budget r)
    (one : SingleCall tr) (failed : tr.middle.halt.why.success = false) :
    ∃ earlier child,
      (back d r tr).current.entries = r.current.entries ++ earlier ++ warmCharge d ∧
      (attempt d r tr).current.entries = (back d r tr).current.entries ++ balanceCharge d ++ child ∧
      (back d r tr).current.ledger.dirties = (charged d r tr).current.ledger.dirties := by
  obtain ⟨earlier,before⟩ := suffix (save r) one.early
  obtain ⟨child,after⟩ := childSuffix one d r
  rw [dispatched checked.route,failed,if_neg (by decide : ¬ false = true)]
  refine ⟨earlier,child,?_,?_,rfl⟩
  · rw [restore,access checked ready,before]
    rfl
  · rw [after,transferEntries checked ready]
    rfl

end Ghost.VMRevisions

#print axioms Ghost.VMRevisions.access
#print axioms Ghost.VMRevisions.chargedAccounts
#print axioms Ghost.VMRevisions.transferEntries
#print axioms Ghost.VMRevisions.transferOffset
#print axioms Ghost.VMRevisions.childSuffix
#print axioms Ghost.VMRevisions.parentSuffix
#print axioms Ghost.VMRevisions.retainedPrefix
