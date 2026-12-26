import MixedValue

namespace Ghost.DataFlow

open Ghost.Opening (Holder)
open Ghost.NoteStock (Book)

-- A branch extension remembers both marker domains independently.
structure Kept (b c : Book) : Prop where
  spent : ∀ i, i ∈ b.used → i ∈ c.used
  marked : ∀ i, i ∈ b.markers → i ∈ c.markers
  issued : ∀ i, i ∈ b.issued → i ∈ c.issued

structure Keeps (q u : Ledger) : Prop where
  coins : Kept q.coin.book u.coin.book
  files : Kept q.files u.files

variable {xs : List Holder} {p q u v : Ledger} {room : Nat} {a : Item} {r : Block}
  {as : List Item} {rs : List Block}

theorem Kept.same (b : Book) : Kept b b :=
  ⟨fun _ h => h,fun _ h => h,fun _ h => h⟩

theorem Kept.trans {b c d : Book} (l : Kept b c) (h : Kept c d) : Kept b d :=
  ⟨fun i x => h.spent i (l.spent i x),fun i x => h.marked i (l.marked i x),
   fun i x => h.issued i (l.issued i x)⟩

theorem Keeps.same (q : Ledger) : Keeps q q := ⟨.same _,.same _⟩

theorem Keeps.trans (l : Keeps q u) (h : Keeps u v) : Keeps q v :=
  ⟨l.coins.trans h.coins,l.files.trans h.files⟩

theorem singleKeeps (valid : Valid q) (yes : one xs p q r room a = some u) : Keeps q u := by
  have coin := NoteStock.step valid.coins (taken yes).2.1
  have file := transition valid.files (taken yes).2.2.1
  exact ⟨⟨coin.retained,coin.remembered,coin.earlier⟩,
    ⟨file.retained,file.remembered,file.earlier⟩⟩

theorem fitStable (hdr : fits xs q r) (yes : one xs p q r room a = some u) : fits xs u r := by
  obtain ⟨parent,bases⟩ := sameHeader yes
  unfold fits
  rw [parent,bases]
  exact hdr

theorem sequenceKeeps (valid : Valid q) (hdr : fits xs q r)
    (yes : many xs p r q room as = some u) :
    Valid u ∧ Keeps q u ∧ u.coin.parent = q.coin.parent ∧ u.coin.bases = q.coin.bases := by
  induction as generalizing q room with
  | nil => cases yes; exact ⟨valid,.same _,rfl,rfl⟩
  | cons a as ih =>
    rw [many] at yes
    cases h : one xs p q r room a with
    | none => simp [h] at yes
    | some t =>
      rw [h,Option.bind_some] at yes
      obtain ⟨ok,kept,old,bases⟩ := ih (afterOne valid hdr h) (fitStable hdr h) yes
      obtain ⟨parent,fees⟩ := sameHeader h
      exact ⟨ok,(singleKeeps valid h).trans kept,old.trans parent,bases.trans fees⟩

theorem nextKeeps (valid : Valid q) (yes : step xs q r = some u) :
    Valid u ∧ Keeps q u ∧ u.coin.bases = q.coin.bases ++ [r.base] := by
  obtain ⟨hdr,t,visit,rfl⟩ := formed yes
  obtain ⟨ok,kept,_,fees⟩ := sequenceKeeps valid hdr visit
  refine ⟨⟨ok.coins,ok.files,ok.funds,ok.slots,ok.bounds.coins,?_⟩,⟨kept.coins,kept.files⟩,?_⟩
  · intro b mem
    rcases List.mem_append.mp mem with prior | last
    · exact ok.bounds.prices b prior
    · rw [List.mem_singleton.mp last]; exact headerBase hdr
  · exact congrArg (fun f => f ++ [r.base]) fees

theorem later (valid : Valid q) (yes : run xs q rs = some u) :
    Valid u ∧ Keeps q u ∧ u.coin.bases = q.coin.bases ++ rs.map Block.base := by
  induction rs generalizing q with
  | nil => cases yes; simp [valid,Keeps.same]
  | cons r rs ih =>
    rw [run] at yes
    cases h : step xs q r with
    | none => simp [h] at yes
    | some t =>
      rw [h,Option.bind_some] at yes
      obtain ⟨ok,kept,fees⟩ := nextKeeps valid h
      obtain ⟨sound,rest,bases⟩ := ih ok yes
      exact ⟨sound,kept.trans rest,by rw [bases,fees,List.append_assoc]; rfl⟩

#print axioms Kept.same
#print axioms Kept.trans
#print axioms Keeps.same
#print axioms Keeps.trans
#print axioms singleKeeps
#print axioms fitStable
#print axioms sequenceKeeps
#print axioms nextKeeps
#print axioms later

end Ghost.DataFlow
