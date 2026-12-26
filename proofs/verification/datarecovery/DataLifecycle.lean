import DataTrial

namespace Ghost.DataRecovery
open Ghost.Recovery

variable {network : Nat} {q r : Plan} {s : State} {pred : Predecessor}
  {fs gs : List Frame} {xs : Spends}

theorem retrySame (aligned : Aligned s.index xs)
    (bad : (refresh pred network q s fs).error = some issue) (r : Plan) (gs : List Frame) :
    refresh pred network r (refresh pred network q s fs).saved gs = refresh pred network r s gs := by
  rw [(failureRetainsEverything aligned bad).1]

theorem allSpends (aligned : Aligned s.index xs) (ok : (refresh pred network q s fs).error = none) :
    Aligned (runTrial pred q s fs).last.state.index (xs ++ logs (fs.map block)) :=
  writtenIndex aligned (coversBoth ok).2.2.2.2.1

theorem fromGenesis {g a b : Nat} (ok : (refresh pred network q (genesis g a b) fs).error = none) :
    Aligned (runTrial pred q (genesis g a b) fs).last.state.index (logs (fs.map block)) ∧
    (refresh pred network q (genesis g a b) fs).saved.boundary.height = q.height := by
  exact ⟨allSpends initialAligned ok,(savedIndex initialAligned ok).1⟩

theorem atReceipt (aligned : Aligned s.index xs) (ok : (refresh pred network q s fs).error = none)
    (found : row ∈ (refresh pred network q s fs).rows)
    (checked : readAt current row.stored = some (state, some code)) :
    current = (⟨q.network,q.tip.hash⟩ : Tip) ∧
    ∃ i, state = .spent (i+1) ∧ (xs ++ logs (fs.map block))[i]? = some (row.item.marker,code) :=
  receiptBacked (allSpends aligned ok) (successRetainsSelection aligned ok).2 found checked

-- The log agrees with a complete replay of a linked history, under
-- datareturn's explicit equal-block binding on the compared headers.
theorem replayAgreement {all prior : List Block} {start : Boundary}
    (full : accept (chain q) start all = true) (before : Linked start prior s.boundary)
    (aligned : Aligned s.index (logs prior)) (ok : (refresh pred network q s fs).error = none)
    (auth : bound all (prior ++ fs.map block)) :
    Aligned (runTrial pred q s fs).last.state.index (logs all) := by
  rw [correctReplay full before (coversBoth ok).1 auth]
  exact allSpends aligned ok

theorem selectedExactly (ok : (refresh pred network q s fs).error = none) :
    (∀ b ∈ (window q s fs).map block, through b.atBlock.height q.height = true) ∧
    (∀ b ∈ (suffix q s fs).map block, through b.atBlock.height q.height = false) := by
  have hg := (coversBoth ok).2.1
  change failureOf network q s (runTrial pred q s fs) = none at ok
  obtain ⟨_,first,last,_⟩ := successIff.mp ok
  have early := (replayed (pred := pred) (q := q) (s := s) (fs := window q s fs) first).1
  have late := (replayed (pred := pred) (q := q) (s := freeze (runTrial pred q s fs).first.state)
    (fs := suffix q s fs) last).1
  constructor
  · intro b mem
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp mem
    have lim := (contiguous early _).mpr ⟨i,h,rfl⟩
    exact decide_eq_true (Nat.le_trans lim.2 (Nat.le_of_eq hg))
  intro b mem
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp mem
  have lim := (contiguous late _).mpr ⟨i,h,rfl⟩
  have after : q.height < _ := lt_of_eq_of_lt hg.symm lim.1
  exact decide_eq_false (Nat.not_le_of_gt after)

theorem unchangedSelection (aligned : Aligned s.index xs) (ok : (refresh pred network q s fs).error = none)
    (old : q.height = s.boundary.height) :
    (refresh pred network q s fs).saved = s ∧
    records (view q) (runTrial pred q s fs).last.state.index s.scan.items =
      some (refresh pred network q s fs).rows := by
  have same : (runTrial pred q s fs).first.state = s := by simp [runTrial,window,old,replay]
  have pair := successRetainsSelection aligned ok
  dsimp only at pair
  rwa [same] at pair

theorem replacementAt {i : Nat} (aligned : Aligned s.index xs)
    (left : (refresh pred network q s fs).error = none)
    (right : (refresh pred network r s gs).error = none)
    (old : q.height = s.boundary.height) (same : r.height = s.boundary.height)
    (hit : s.scan.items[i]? = some x) :
    let a := (refresh pred network q s fs).rows
    let b := (refresh pred network r s gs).rows
    ∃ u v, a[i]? = some u ∧ b[i]? = some v ∧ u.item = x ∧ v.item = x ∧
      u.stored.tip = (view q).tip ∧ v.stored.tip = (view r).tip ∧
      ((u.stored.status,u.stored.purpose) = (v.stored.status,v.stored.purpose) ↔
        sameRows (logs (fs.map block)) (logs (gs.map block)) x.marker) := by
  have a := (unchangedSelection aligned left old).2
  have b := (unchangedSelection aligned right same).2
  have nonzero := ((recordSuccess _ _ _).mp a).1
  have nz : x.marker ≠ 0 := by
    intro zero
    apply nonzero
    exact List.mem_map.mpr ⟨x, List.mem_of_getElem? hit,zero⟩
  have eq := unchangedOnReplacement aligned (coversBoth left).2.2.2.2.1 (coversBoth right).2.2.2.2.1 nz
  refine ⟨record (view q) (runTrial pred q s fs).last.state.index x,
    record (view r) (runTrial pred r s gs).last.state.index x, ?_, ?_,rfl,rfl,rfl,rfl,eq⟩
  · rw [(everyRecord a i).2,hit]; rfl
  · rw [(everyRecord b i).2,hit]; rfl

#print axioms retrySame
#print axioms allSpends
#print axioms fromGenesis
#print axioms atReceipt
#print axioms replayAgreement
#print axioms selectedExactly
#print axioms unchangedSelection
#print axioms replacementAt

end Ghost.DataRecovery
