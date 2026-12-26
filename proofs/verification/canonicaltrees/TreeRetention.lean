import TreeFollow

namespace Ghost.CanonicalTrees

variable {s : Local} {q : Proof} {bs : List Block} {a : Nat}

def combined (s : Local) (q : Proof) (bs : List Block) (a : Nat) :=
  s.journal.take (a-s.checkpoint) ++ (trial s q bs a).entries

theorem rangePrefix {m n : Nat} (bounded : m ≤ n) (start : Nat) :
    (List.range' start n).take m = List.range' start m := by
  apply List.ext_getElem
  · simp [bounded]
  intro i ha hb
  rw [List.getElem_take,List.getElem_range',List.getElem_range']

theorem combinedValid (h : Sound s) (go : select s q bs = .attach a)
    (ok : (trial s q bs a).error = none) :
    (∃ base, Journal base (combined s q bs a) (trial s q bs a).state) ∧
    heights (combined s q bs a) = List.range' (s.checkpoint+1) (q.tip-s.checkpoint) := by
  obtain ⟨base,left,_⟩ := priorSplit h a
  obtain ⟨right,projection⟩ := runAccepted ok
  refine ⟨⟨base,splice left right⟩,?_⟩
  obtain ⟨_,hit,_,_,order⟩ := attachIff.mp go
  obtain ⟨lo,_,hi,bound,_⟩ := (greatest hit).1
  rw [tipHeight h] at hi
  have short : heights (s.journal.take (a-s.checkpoint)) =
      List.range' (s.checkpoint+1) (a-s.checkpoint) := by
    rw [heights,List.map_take,←heights,h.ordered,rangePrefix (by omega)]
  have extension : heights (trial s q bs a).entries = List.range' (a+1) (q.tip-a) := by
    have steps := congrArg (List.map Block.height) projection
    rw [List.map_map,(orderedIff.mp order).2] at steps
    exact steps
  rw [combined,heights,List.map_append]
  change heights _ ++ heights _ = _
  rw [short,extension,show a+1 = (s.checkpoint+1)+1*(a-s.checkpoint) by omega,
      List.range'_append,show (a-s.checkpoint)+(q.tip-a) = q.tip-s.checkpoint by omega]

theorem publishedWindow (h : Sound s) (go : select s q bs = .attach a)
    (ok : (trial s q bs a).error = none) :
    let t := publish s q bs a (trial s q bs a)
    Sound t ∧ t.journal.length = min (q.tip-s.checkpoint) s.window ∧
      tip t = q.tip ∧ t.network = some q.network := by
  obtain ⟨⟨base,path⟩,ordered⟩ := combinedValid h go ok
  obtain ⟨_,hit,_,_,_⟩ := attachIff.mp go
  obtain ⟨lo,_,_,bound,_⟩ := (greatest hit).1
  have allLength := congrArg List.length ordered
  rw [heights,List.length_map,List.length_range'] at allLength
  let floor := tailStart s.checkpoint q.tip s.window
  let kept := publish s q bs a (trial s q bs a)
  have above : s.checkpoint ≤ floor := Nat.le_max_left _ _
  have below : floor ≤ q.tip := by unfold floor tailStart; omega
  have rows : kept.journal = (combined s q bs a).drop (floor-s.checkpoint) :=
    retainedIsDrop h go ok floor
  have total : kept.journal.length = q.tip - floor := by
    rw [rows,List.length_drop,allLength]
    omega
  have size : kept.journal.length = min (q.tip-s.checkpoint) s.window := by
    rw [total]
    unfold floor tailStart
    omega
  have sound : Sound kept := by
    refine ⟨h.positive,?_,?_,?_⟩
    · rw [size]; exact Nat.min_le_right _ _
    · change heights kept.journal = List.range' (floor+1) kept.journal.length
      rw [total,rows,heights,List.map_drop,← heights,ordered,List.drop_range']
      congr 1 <;> omega
    · obtain ⟨mid,_,suffix⟩ := cutJournal path (floor-s.checkpoint)
      rw [rows]
      exact ⟨mid,suffix⟩
  have matchTip : tip kept = q.tip := by
    rw [tipHeight sound,total]
    exact Nat.add_sub_of_le below
  exact ⟨sound,size,matchTip,rfl⟩

theorem maintained (h : Sound s) (q : Proof) (bs : List Block) :
    Sound (follow s q bs).2 := by
  by_cases go : ∃ a, select s q bs = .attach a
  · obtain ⟨a,selected⟩ := go
    cases ok : (trial s q bs a).error with
    | none => rw [successReport selected ok]; exact (publishedWindow h selected ok).1
    | some issue =>
      obtain ⟨height,cause⟩ := issue
      rw [refusedUnchanged h selected ok]
      exact h
  rw [stopped (not_exists.mp go)]
  exact h

theorem retainedDepth (h : Sound s) (q : Proof) (bs : List Block) :
    let t := (follow s q bs).2
    t.journal.length ≤ t.window ∧ tip t - t.checkpoint = t.journal.length := by
  have good := maintained h q bs
  exact ⟨good.bounded,by rw [tipHeight good,Nat.add_sub_cancel_left]⟩

#print axioms rangePrefix
#print axioms combinedValid
#print axioms publishedWindow
#print axioms maintained
#print axioms retainedDepth

end Ghost.CanonicalTrees
