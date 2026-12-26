import Recovery

namespace Ghost.PathRecovery

variable {op : Operations} {d prev : Disk} {p q : Image} {xs : List Entry} {m : Meta}
variable {target : Root} {archives : List Archive} {order : Order}

def completeRange (target : Root) : List Archive → Prop
  | [] => True
  | a :: as => ∃ m, getMeta a.header = some m ∧ m.parent = target ∧
      m.incomplete = [] ∧ completeRange m.root as

theorem scanIff (target : Root) (xs : List Archive) :
    (scan target xs).isSome = true ↔ completeRange target xs := by
  induction xs generalizing target with
  | nil => simp [scan,completeRange]
  | cons a xs ih =>
    cases read : getMeta a.header with
    | none => simp [scan,read,completeRange]
    | some h =>
      by_cases p : h.parent = target <;> by_cases c : h.incomplete = [] <;>
        simp [scan,read,completeRange,p,c,ih]

theorem canRecover (id head : Nat) :
    recoverable target (some id) head archives = true ↔
    id < head ∧ archives.length = head-id ∧ completeRange target archives := by
  simp [recoverable,scanIff,and_assoc]

theorem batchBounds (start left : Nat) (more : 0 < left) (fits : start + left < 2^64) :
    let n := batchSize left
    0 < n ∧ n ≤ 10000 ∧ n ≤ left ∧ left - n < left ∧ start + n < 2^64 ∧
    (start + n) + (left - n) = start + left := by
  simp only [batchSize]
  omega

theorem diskMismatch (h : m.root ≠ d.root) :
    nodeRevert op d m xs = .error .head := by simp [nodeRevert,h]

theorem incomplete (right : m.root = d.root) (flagged : m.incomplete ≠ []) :
    nodeRevert op d m xs = .error .incomplete := by simp [nodeRevert,right,flagged]

theorem noPastZero (right : m.root = d.root) (full : m.incomplete = []) (first : d.id = 0) :
    nodeRevert op d m xs = .error .zero := by simp [nodeRevert,right,full,first]

theorem noPost (op : Operations) (xs : List Slot) :
    nodeDelete op none xs = .error .missing := rfl

theorem noForeignSlot (op : Operations) (a : Account) (xs : List Slot)
    (unexpected : ∃ x ∈ xs, x.old ≠ []) :
    nodeDelete op (some a) xs = .error .unexpected := by
  have invalid : xs.any (fun x => !x.old.isEmpty) = true := by simpa using unexpected
  simp [nodeDelete,invalid]

theorem storageMismatch (op : Operations) (p : Option Account) (e : Entry) (r : Root)
    (good : op.decode e.old = some r) (wrong : op.storage (nodeSlots (contents p) e.slots) ≠ r) :
    nodeUpdate op p e = .error .storage := by simp [nodeUpdate,good,wrong]

theorem wrongWorld (result : nodeRows op p xs = .ok q) (wrong : op.world q ≠ target) :
    nodeApply op target p xs = .error .world := by simp [nodeApply,result,wrong]

theorem checkedWorld (ok : nodeApply op target p xs = .ok q) : op.world q = target := by
  unfold nodeApply at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · cases ok
      exact Classical.byContradiction (by assumption)

theorem checkedDisk (ok : nodeRevert op d m xs = .ok prev) :
    m.root = d.root ∧ m.incomplete = [] ∧ 0 < d.id ∧ prev.id + 1 = d.id ∧
    prev.root = m.parent ∧ op.world prev.state = m.parent := by
  by_cases n : m.root = d.root
  · by_cases full : m.incomplete = []
    · by_cases zero : d.id = 0
      · rw [noPastZero n full zero] at ok
        contradiction
      · simp [nodeRevert,n,full,zero] at ok
        cases applyResult : nodeApply op m.parent d.state xs with
        | error => simp [applyResult] at ok
        | ok out =>
          simp [applyResult] at ok
          subst prev
          exact ⟨n,full,by omega,by simp;omega,rfl,checkedWorld applyResult⟩
    · rw [incomplete n full] at ok
      contradiction
  · rw [diskMismatch n] at ok
    contradiction

theorem checkedWalk (ok : walk op order target d archives = .ok prev) :
    prev.root = target ∧ prev.id ≤ d.id ∧ d.id - prev.id ≤ archives.length := by
  induction archives generalizing d with
  | nil =>
    simp only [walk] at ok
    split at ok
    · cases ok
      simp_all
    · contradiction
  | cons a as ih =>
    simp only [walk] at ok
    split at ok
    · cases ok
      simp_all
    next more =>
      unfold readDelta at ok
      cases row : readHistory a with
      | none => simp [row] at ok
      | some h =>
        cases next : nodeRevert op d h.header (order h.entries) with
        | error => simp [row,next] at ok
        | ok disk =>
          simp only [row,next] at ok
          obtain ⟨done,idBound,steps⟩ := ih ok
          have earlier := (checkedDisk next).2.2.2.1
          rw [List.length_cons]
          exact ⟨done,by omega,by omega⟩

end Ghost.PathRecovery

#print axioms Ghost.PathRecovery.scanIff
#print axioms Ghost.PathRecovery.canRecover
#print axioms Ghost.PathRecovery.batchBounds
#print axioms Ghost.PathRecovery.diskMismatch
#print axioms Ghost.PathRecovery.incomplete
#print axioms Ghost.PathRecovery.noPastZero
#print axioms Ghost.PathRecovery.noPost
#print axioms Ghost.PathRecovery.noForeignSlot
#print axioms Ghost.PathRecovery.storageMismatch
#print axioms Ghost.PathRecovery.wrongWorld
#print axioms Ghost.PathRecovery.checkedWorld
#print axioms Ghost.PathRecovery.checkedDisk
#print axioms Ghost.PathRecovery.checkedWalk
