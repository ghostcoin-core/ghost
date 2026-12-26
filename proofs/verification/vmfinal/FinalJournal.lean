import FinalScript
import SiblingLogs

namespace Ghost.VMFinal

open Ghost.StateFinal
open Ghost.VMCalls (Work copyRun save)
open Ghost.Rollback (Reference Edit Entry applyEdit change accountEdit record)
open Ghost.VMSiblings (Env Batch Verified)

def localOps : Work → Bool
  | .skip => true
  | .edit (.storage ..) | .edit (.slot ..) | .edit (.transient ..)
  | .edit (.refund _) | .edit (.log ..) | .edit (.address _) => true
  | .edit _ => false
  | .pair x y => localOps x && localOps y
  | .scope _ body => localOps body

theorem owned {a : Nat} {w : Work} (mine : VMStateful.owned a w) : localOps w := by
  induction w with
  | skip => rfl
  | edit edit => cases edit <;> first | rfl | contradiction
  | pair x y left right =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp mine
    exact Bool.and_eq_true_iff.mpr ⟨left one,right two⟩
  | scope failed child ih => exact ih mine

theorem family {e : Env} {budget : Nat} {s : VMFlow.Machine} {w : VMFlow.World} {tr : Batch}
    (verified : Verified e budget s w tr) : localOps (tr.work e) := by
  induction verified with
  | done last _ => exact owned last.edits
  | @more _ x rest v _ ih =>
    simp only [Batch.work,VMSiblings.Turn.work,VMSiblings.effects,VMCalls.effects,
      v.run.entered,VMCalls.snapshots,↓reduceIte,localOps,owned v.prefixRun.edits,owned v.child.edits,ih]
    rfl

def capture (owner : Nat) : Entry → Option (Key × Word)
  | .storageChange a k v => if a = owner then some (k,v) else none
  | _ => none

def logged (owner : Nat) (r : Reference) := r.current.entries.filterMap (capture owner)

def shows (owner : Nat) (obj : Rollback.Account) (r : Reference) (t : Table) :=
  (VMFlow.view r).objects owner = some {obj with storage := book t}

structure Linked (owner : Nat) (obj : Rollback.Account) (r after : Reference) (out : Run) : Prop where
  visible : shows owner obj after out.cells
  history : logged owner after = logged owner r ++ out.entries

variable {owner : Nat} {obj : Rollback.Account} {r : Reference} {c : Bool} {t : Table}
  {x : Edit} {body : Work}

theorem ownStore (source : Backend) (h : All c t) (seen : shows owner obj r t) (k v : Nat) :
    Linked owner obj r (copyRun r (.edit (.storage owner k v)))
      (run source c owner t (.edit (.storage owner k v))) := by
  have settled := (write source h k v).value
  have entry := (writeExact source (h k) v).2.2.2.1
  simp only [shows,VMFlow.view] at seen
  constructor
  · simp only [shows,VMFlow.view,copyRun,run,↓reduceIte,settled,applyEdit,change,seen,Option.getD_some]
    by_cases same : book t k = v
    · rw [if_pos same,← same,identical]
      exact seen
    · rw [if_neg same]
      simp [accountEdit,seen,record,Rollback.View.set,Rollback.put]
      rfl
  · simp only [logged,copyRun,run,↓reduceIte,nodeWrite,entry,applyEdit,change,seen,Option.getD_some]
    by_cases same : book t k = v
    · have eq : latest (t k) = v := same
      simp [same,eq]
    · have diff : latest (t k) ≠ v := same
      simp [diff,accountEdit,seen,record,List.filterMap_append,capture,book]

theorem otherStore (source : Backend) (seen : shows owner obj r t) {a : Nat} (diff : a ≠ owner)
    (k v : Nat) :
    Linked owner obj r (copyRun r (.edit (.storage a k v)))
      (run source c owner t (.edit (.storage a k v))) := by
  simp only [run,if_neg diff,copyRun,applyEdit,change,accountEdit]
  cases found : (VMFlow.view r).objects a with
  | none =>
    unfold VMFlow.view at found
    simp [found]
    exact ⟨seen,by simp⟩
  | some old =>
    unfold VMFlow.view at found
    simp only [found,Option.map_some,Option.getD_some]
    by_cases same : old.storage k = v
    · rw [if_pos same]
      exact ⟨seen,by simp⟩
    · rw [if_neg same]
      unfold shows VMFlow.view at seen
      exact ⟨by simp [shows,VMFlow.view,record,Rollback.View.set,Rollback.put,Ne.symm diff,seen],
        by simp [logged,record,List.filterMap_append,capture,diff]⟩

theorem oneEdit (source : Backend) (h : All c t) (seen : shows owner obj r t)
    (ok : localOps (.edit x)) :
    Linked owner obj r (copyRun r (.edit x)) (run source c owner t (.edit x)) := by
  cases x with
  | storage a k v =>
    by_cases eq : a = owner
    · subst a; exact ownStore source h seen k v
    · exact otherStore source seen eq k v
  | refund | log => exact ⟨seen,by simp [logged,copyRun,applyEdit,change,record,capture,run]⟩
  | address a =>
    by_cases hot : r.current.ledger.view.warm a <;>
      exact ⟨by simpa [shows,VMFlow.view,run,copyRun,applyEdit,change,hot,record] using seen,
        by simp [logged,copyRun,applyEdit,change,hot,record,capture,run]⟩
  | slot a k =>
    by_cases hot : r.current.ledger.view.slots (a,k) <;>
      exact ⟨by simpa [shows,VMFlow.view,run,copyRun,applyEdit,change,hot,record] using seen,
        by simp [logged,copyRun,applyEdit,change,hot,record,capture,run]⟩
  | transient a k v =>
    by_cases hot : r.current.ledger.view.transient (a,k) = v <;>
      exact ⟨by simpa [shows,VMFlow.view,run,copyRun,applyEdit,change,hot,record] using seen,
        by simp [logged,copyRun,applyEdit,change,hot,record,capture,run]⟩
  | _ => contradiction

theorem linked (source : Backend) (h : All c t) (seen : shows owner obj r t) (ok : localOps body) :
    Linked owner obj r (copyRun r body) (run source c owner t body) := by
  induction body generalizing r t with
  | skip => exact ⟨seen,by simp [run,copyRun]⟩
  | edit _ => exact oneEdit source h seen ok
  | pair a b left right =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
    have start := left h seen one
    have done := right (replay source h owner a).ready.good start.visible two
    exact ⟨done.visible,by rw [run,copyRun,done.history,start.history,List.append_assoc]⟩
  | scope failed child ih =>
    cases failed with
    | false =>
      have result := ih h (r := save r) seen ok
      exact ⟨result.visible,result.history⟩
    | true =>
      have flat : book (run source c owner t (.scope true child)).cells = book t :=
        (replay source h owner (.scope true child)).ready.value
      refine ⟨?_,by simp [run,copyRun,logged]⟩
      unfold shows
      rw [flat]
      exact seen

end Ghost.VMFinal

#print axioms Ghost.VMFinal.owned
#print axioms Ghost.VMFinal.family
#print axioms Ghost.VMFinal.ownStore
#print axioms Ghost.VMFinal.otherStore
#print axioms Ghost.VMFinal.oneEdit
#print axioms Ghost.VMFinal.linked
