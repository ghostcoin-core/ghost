import FrontArchive

namespace Ghost.Opening
namespace Frontier

structure Row where
  place : Location
  leaf : Digest

-- One tree kind, one retained history. Rows are successful appends
-- in chronological order. Refused or reverted calls leave no row.
inductive Runs (K : Hash) (tag : List Nat) :
    Tree → Tape → List Row → Tree → Tape → Prop
  | done (s t) : Runs K tag s t [] s t
  | more {s t height v rows out after}
      (accepted : Tree.accepts s height v)
      (tail : Runs K tag (s.apply K tag height v) (save t s.next v) rows out after) :
      Runs K tag s t (⟨s.next,v⟩::rows) out after

variable {K : Hash} {tag : List Nat} {s out : Tree} {t after : Tape} {rows : List Row}

theorem retains (h : Runs K tag s t rows out after) :
    out.size = s.size + rows.length := by
  induction h with
  | done => simp only [List.length_nil,Nat.add_zero]
  | more _ _ ih =>
    rw [ih,advances,List.length_cons]
    omega

theorem endsHonest (h : Runs K tag s t rows out after) (ok : Honest K tag s t) :
    Honest K tag out after := by
  induction h with
  | done => exact ok
  | more accepted _ ih => exact ih (tapeStep ok accepted)

theorem oldLeaves (h : Runs K tag s t rows out after) (p : Location) (prior : p.global < s.size) :
    recorded after p = recorded t p := by
  induction h with
  | done => rfl
  | more _ _ ih =>
    rw [ih (by rw [advances]; omega),storeEarlier _ _ _ _ (by rw [nextAgrees]; exact prior)]

theorem replayAdds (h : Runs K tag s t rows out after) {r : Row} (mem : r ∈ rows) :
    r.place.valid ∧ s.size ≤ r.place.global ∧ r.place.global < out.size ∧
    recorded after r.place = r.leaf := by
  induction h with
  | done => contradiction
  | @more s t height v rest out after accepted tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · refine ⟨legal accepted,?_,?_,?_⟩
      · exact Nat.le_of_eq (nextAgrees s).symm
      · change s.next.global < _
        rw [nextAgrees,retains tail,advances]
        omega
      · rw [oldLeaves tail _ (by rw [advances,nextAgrees]; exact Nat.lt_succ_self _)]
        exact storeHere _ _ _
    · obtain ⟨pos,before,last,value⟩ := ih later
      rw [advances] at before
      exact ⟨pos,by omega,last,value⟩

theorem uniqueLocations (h : Runs K tag s t rows out after) :
    (rows.map (fun r => r.place.global)).Nodup := by
  induction h with
  | done => exact List.nodup_nil
  | @more s t height v rest out after accepted tail ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro bad
    obtain ⟨r,mem,eq⟩ := List.mem_map.mp bad
    have order := (replayAdds tail mem).2.1
    change r.place.global = s.next.global at eq
    rw [eq,nextAgrees,advances] at order
    omega

-- A later header for this same tree authenticates the exact earlier
-- leaf, even after unrelated intervening deposits and change appends.
theorem finalLeaf (ok : Honest K tag s t) (h : Runs K tag s t rows out after)
    {r : Row} (mem : r ∈ rows) (tree : r.place.tree = out.number) :
    let p := proof K tag (after out.number) r.place.position
    p.pos nodeDepth = r.place.position ∧
      p.fold K tag r.leaf nodeDepth = out.head K tag := by
  have data := replayAdds h mem
  have leaf := data.2.2.2
  rw [recorded,tree] at leaf
  have witness := authenticated (endsHonest h ok).active data.1.2.1
  exact ⟨witness.1,by rw [← leaf]; exact witness.2⟩

theorem sizeLimit (h : Runs K tag s t rows out after) (prior : s.size ≤ nodeNoGlobalPosition) :
    out.size ≤ nodeNoGlobalPosition := by
  induction h with
  | done => exact prior
  | more accepted _ ih =>
    apply ih
    rw [advances]
    exact (roomNext accepted).2.1

theorem leafCapacity (h : Runs K tag firstTree (emptyTape K tag) rows out after) :
    rows.length ≤ nodeNoGlobalPosition := by
  have hi := sizeLimit h (by decide)
  rw [retains h] at hi
  exact Nat.le_trans (Nat.le_add_left _ _) hi

end Frontier

end Ghost.Opening
#print axioms Ghost.Opening.Frontier.retains
#print axioms Ghost.Opening.Frontier.endsHonest
#print axioms Ghost.Opening.Frontier.oldLeaves
#print axioms Ghost.Opening.Frontier.replayAdds
#print axioms Ghost.Opening.Frontier.uniqueLocations
#print axioms Ghost.Opening.Frontier.finalLeaf
#print axioms Ghost.Opening.Frontier.sizeLimit
#print axioms Ghost.Opening.Frontier.leafCapacity
