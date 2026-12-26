import AccountLifecycle

namespace Ghost.AccountJournal

theorem addZeroMissing (w : Work) (a : Address) (missing : w.journal.values.rows a = none) :
    let result := nodeWrite w (.add a 0)
    result.journal.entries = w.journal.entries ++ [.create a,.touch a] ∧
    result.extra = w.extra + if a = 3 then 1 else 0 := by
  have found := (newAccount _ _ missing).1
  have entry := (newAccount _ _ missing).2
  have make : nodeEnsure w.journal a = nodeCreate w.journal a := by
    simp [nodeEnsure,nodeLive,missing]
  simp [nodeWrite,nodeOp,nodeAdd,make,found,nodeEmpty,nodeRecord,entry,nodeSpecial]

theorem subZeroMissing (w : Work) (a : Address) (missing : w.journal.values.rows a = none) :
    let result := nodeWrite w (.sub a 0)
    result.journal.entries = w.journal.entries ++ [.create a] ∧ result.extra = w.extra := by
  simp [nodeWrite,nodeOp,nodeSub,nodeEnsure,nodeLive,missing,(newAccount _ _ missing).2]

theorem touchEmpty (w : Work) (a : Address) (r : Row)
    (live : nodeLive w.journal.values a = some r) (empty : nodeEmpty r.obj = true) :
    let result := nodeWrite w (.add a 0)
    result.journal.values = w.journal.values ∧
    result.journal.entries = w.journal.entries ++ [.touch a] ∧
    result.journal.now.counts a = w.journal.now.counts a + 1 ∧
    result.extra = w.extra + if a = 3 then 1 else 0 := by
  simp only [nodeWrite,nodeOp,nodeAdd,nodeEnsure,live]
  simp [live,empty,nodeSpecial,nodeRecord,nodeCount,nodeAffected,readAt]
  <;> rfl

theorem touchNonempty (w : Work) (a : Address) (r : Row)
    (live : nodeLive w.journal.values a = some r) (full : nodeEmpty r.obj = false) :
    nodeWrite w (.add a 0) = w := by
  simp [nodeWrite,nodeOp,nodeAdd,nodeEnsure,live,full]

theorem touchMany (n : Nat) (w : Work) (a : Address) (r : Row)
    (live : nodeLive w.journal.values a = some r) (empty : nodeEmpty r.obj = true) :
    let result := writes w (List.replicate n (.add a 0))
    result.journal.values = w.journal.values ∧
    result.journal.entries = w.journal.entries ++ List.replicate n (.touch a) ∧
    result.journal.now.counts a = w.journal.now.counts a + n ∧
    result.extra = w.extra + if a = 3 then n else 0 := by
  induction n generalizing w with
  | zero => simp [writes]
  | succ n ih =>
    obtain ⟨same,entry,count,explicit⟩ := touchEmpty w a r live empty
    have next : nodeLive (nodeWrite w (.add a 0)).journal.values a = some r := by
      rw [same,live]
    obtain ⟨v,es,d,e⟩ := ih _ next
    simp only [List.replicate_succ, writes, List.foldl_cons]
    change (writes _ _).journal.values = _ ∧ _
    rw [v, same]
    refine ⟨rfl,?_,?_,?_⟩
    · change (writes _ _).journal.entries = _
      simp [es,entry]
    · change (writes _ _).journal.now.counts a = _
      rw [d,count]
      omega
    · change (writes _ _).extra = _
      rw [e,explicit]
      split <;> omega

theorem revertTouches (n : Nat) (s : DB) (a : Address) (r : Row)
    (live : nodeLive s.current.journal.values a = some r) (empty : nodeEmpty r.obj = true)
    (fresh : ∀ x ∈ s.live, x.id < s.nextId) :
    let after := execute (nodeSnapshot s).2 (List.replicate n (.add a 0))
    nodeRevert after s.nextId =
      some ⟨⟨s.current.journal,s.current.extra + (if a = 3 then n else 0)⟩,s.live,s.nextId+1⟩ := by
  have explicit := (touchMany n _ _ _ live empty).2.2.2
  have eq := snapshotWrites s (List.replicate n (.add a 0)) fresh
  simp only [execute,nodeSnapshot,explicit] at eq ⊢
  exact eq

end Ghost.AccountJournal

#print axioms Ghost.AccountJournal.addZeroMissing
#print axioms Ghost.AccountJournal.subZeroMissing
#print axioms Ghost.AccountJournal.touchEmpty
#print axioms Ghost.AccountJournal.touchNonempty
#print axioms Ghost.AccountJournal.touchMany
#print axioms Ghost.AccountJournal.revertTouches
