import VisitSpends

namespace Ghost.DataVisitor
open HeaderParse DataRecovery Recovery

def FromNote (x : Entry) (y : Opening) :=
  ∃ d, x.decode = .opened d ∧ correct x.leaf d ∧ y = openedItem x d

theorem added {x : Entry} {y : Opening} {xs}
    (member : y ∈ uniqueOpening xs x) : y ∈ xs ∨ FromNote x y := by
  cases e : x.decode with
  | foreign | malformed => exact .inl (by simpa [uniqueOpening,e] using member)
  | opened d =>
    simp only [uniqueOpening,e] at member
    split at member
    · rename_i fresh
      rcases List.mem_append.mp member with old | new
      · exact .inl old
      · exact .inr ⟨d,e,fresh.1,List.mem_singleton.mp new⟩
    exact .inl member

theorem fromAction {event : Event} {y : Opening} {xs}
    (member : y ∈ addOpening xs event) :
    y ∈ xs ∨ ∃ x, event = .append x ∧ FromNote x y := by
  cases event with
  | bad | spend => exact .inl member
  | append x =>
    rw [addOpening] at member
    rcases added member with old | created
    · split at old
      · contradiction
      · exact .inl old
    · exact .inr ⟨x,rfl,created⟩

theorem fromActions {events : List Event} {y : Opening} {xs}
    (member : y ∈ events.foldl addOpening xs) :
    y ∈ xs ∨ ∃ x, Event.append x ∈ events ∧ FromNote x y := by
  induction events generalizing xs with
  | nil => exact .inl member
  | cons event rest ih =>
    rcases ih member with before | ⟨x,inside,created⟩
    · rcases fromAction before with old | ⟨x,rfl,created⟩
      · exact .inl old
      · exact .inr ⟨x,List.mem_cons_self,created⟩
    · exact .inr ⟨x,List.mem_cons_of_mem _ inside,created⟩

theorem fromSelection {fs : List Frame} {y : Opening} {xs}
    (member : y ∈ desired xs fs) :
    y ∈ xs ∨ ∃ f ∈ fs, ∃ x, Event.append x ∈ f.events ∧ FromNote x y := by
  induction fs generalizing xs with
  | nil => exact .inl member
  | cons f rest ih =>
    rcases ih member with before | ⟨g,inside,created⟩
    · rcases fromActions before with old | created
      · exact .inl old
      · exact .inr ⟨f,List.mem_cons_self,created⟩
    · exact .inr ⟨g,List.mem_cons_of_mem _ inside,created⟩

def selectedWire (q : Plan) (s : State) (bs : List InputBlock) :=
  bs.take (q.height - s.boundary.height)

theorem windowPackets (q s o bs) :
    window q s (history o bs) = history o (selectedWire q s bs) := by
  simp [window,history,selectedWire]

def Source (o : Inputs) (bs : List InputBlock) (y : Opening) :=
  ∃ b ∈ bs, ∃ raw ∈ b.receipts, ∃ x, Commitment o raw x ∧ FromNote x y

variable {o : Inputs} {pred : Predecessor} {q : Plan} {s : State}
  {network : Nat} {bs : List InputBlock} {prior : Spends} {xs : List Opening}

theorem exactOpenings (aligned : Aligned s.index prior) (base : Represents s.scan xs)
    (ok : (restore o pred network q s bs).error = none) :
    let expected := desired xs (history o (selectedWire q s bs))
    Indexed (restore o pred network q s bs).saved.scan expected ∧
    (restore o pred network q s bs).rows.map Record.item = expected := by
  rw [← windowPackets]
  obtain ⟨indexed,rows⟩ := exactRecovery aligned base ok
  refine ⟨indexed,?_⟩
  unfold restore
  rw [rows,List.map_map]
  exact List.map_id _

theorem openingSource {row : Record} (aligned : Aligned s.index prior) (base : Represents s.scan xs)
    (ok : (restore o pred network q s bs).error = none)
    (member : row ∈ (restore o pred network q s bs).rows) :
    row.item ∈ xs ∨ Source o (selectedWire q s bs) row.item := by
  have actual := List.mem_map_of_mem (f := Record.item) member
  rw [(exactOpenings aligned base ok).2] at actual
  rcases fromSelection actual with old | ⟨f,inside,x,app,found⟩
  · exact .inl old
  · obtain ⟨b,selected,rfl⟩ := List.mem_map.mp inside
    have okBlock := allGood ok b (List.mem_of_mem_take selected)
    obtain ⟨raw,mem,entry⟩ := List.mem_flatMap.mp app
    exact .inr ⟨b,selected,raw,mem,x,(commitOrigin (cleanStream okBlock.2 raw mem)).mp entry,found⟩

-- Every returned opening from a complete history has a selected receipt
-- as its source. Its status is decided by the entire checked suffix.
theorem endToEnd {row : Record} {g a b}
    (ok : (restore o pred network q (genesis g a b) bs).error = none)
    (member : row ∈ (restore o pred network q (genesis g a b) bs).rows) :
    Source o (bs.take q.height) row.item ∧
    ((readAt (view q).tip row.stored = some (.unspent,none)) ↔
      ∀ p, ¬Present o bs row.item.marker p) ∧
    (∀ i p, readAt (view q).tip row.stored = some (.spent (i+1),some p) ↔
      (spent o bs)[i]? = some (row.item.marker,p)) ∧
    (∀ p, (∃ i, readAt (view q).tip row.stored = some (.spent (i+1),some p)) ↔
      Present o bs row.item.marker p) := by
  refine ⟨?_,?_,?_,fun p => fromBytes ok member⟩
  · simpa [selectedWire,genesis] using openingSource initialAligned emptyIndex ok member
  · simpa using unspentFromWire initialAligned ok member
  · intro i p
    simpa using atSlot (tip := (view q).tip) (p := p) (i := i) initialAligned ok member

#print axioms added
#print axioms fromAction
#print axioms fromActions
#print axioms fromSelection
#print axioms windowPackets
#print axioms exactOpenings
#print axioms openingSource
#print axioms endToEnd

end Ghost.DataVisitor
