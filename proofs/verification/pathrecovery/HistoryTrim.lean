import RecoveryGuards

namespace Ghost.PathRecovery

variable {op : Operations} {parent post : Image} {hs : List History} {start tail : Nat}

def remaining (ids : StateIDs) (hs : List History) : StateIDs :=
  fun r => if r ∈ hs.map (fun h => h.header.root) then none else ids r

theorem eraseExact (ids : StateIDs) (well : ∀ h ∈ hs, h.header.fits) :
    eraseIDs ids (hs.map writeHistory) = some (remaining ids hs) := by
  induction hs generalizing ids with
  | nil => exact congrArg some (funext fun r => by simp [remaining])
  | cons h hs ih =>
    have head : getMeta (writeHistory h).header = some h.header := metadataBack (well h List.mem_cons_self)
    simp only [List.map_cons,eraseIDs,head,ih _ (fun x mem => well x (List.mem_cons_of_mem _ mem))]
    apply congrArg (fun f : StateIDs => some f)
    funext r
    by_cases equal : r = h.header.root <;> simp [remaining,equal,put]

theorem chainHeaders (chain : Chain op parent post hs) :
    ∀ h ∈ hs, h.header.fits ∧ h.header.root ≠ op.world parent := by
  induction chain with
  | start => simp
  | push older link distinct ih =>
    intro h mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ih h mem
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨link.format.header,link.toRoot ▸ distinct⟩

theorem retainedTarget (chain : Chain op parent post hs) (ids : StateIDs) :
    remaining ids hs (op.world parent) = ids (op.world parent) := by
  unfold remaining
  apply if_neg
  intro mem
  obtain ⟨h,inside,eq⟩ := List.mem_map.mp mem
  exact (chainHeaders chain h inside).2 eq

theorem aboveTarget (ids : StateIDs) {h : History} (mem : h ∈ hs) :
    remaining ids hs h.header.root = none :=
  if_pos (List.mem_map.mpr ⟨h,mem,rfl⟩)

theorem trimRange (ids : StateIDs) (rows : List Archive) (head : Nat)
    (out : head < start ∨ start < tail) : nodeTrim tail head start ids rows = none := by
  simp [nodeTrim,out]

theorem closedRecovery {order : Order} (chain : Chain op parent post hs) (perm : Permutes order)
    (nonempty : hs ≠ []) (ids : StateIDs) (known : ids (op.world parent) = some start)
    (retainedTail : tail ≤ start) :
    retained op order (op.world parent) (layer op post (start+hs.length))
        ids tail (hs.map writeHistory) =
      some (layer op parent start,remaining ids hs) ∧
    remaining ids hs (op.world parent) = some start ∧
    ∀ h ∈ hs, remaining ids hs h.header.root = none := by
  refine ⟨?_,(retainedTarget chain ids).trans known,fun _ mem => aboveTarget ids mem⟩
  simp only [retained,known,recoverParent chain perm start nonempty]
  have well := fun h mem => (chainHeaders chain h mem).1
  simp [layer,nodeTrim,Nat.not_lt_of_ge retainedTail,eraseExact ids well,nonempty]

end Ghost.PathRecovery

#print axioms Ghost.PathRecovery.eraseExact
#print axioms Ghost.PathRecovery.chainHeaders
#print axioms Ghost.PathRecovery.retainedTarget
#print axioms Ghost.PathRecovery.aboveTarget
#print axioms Ghost.PathRecovery.trimRange
#print axioms Ghost.PathRecovery.closedRecovery
