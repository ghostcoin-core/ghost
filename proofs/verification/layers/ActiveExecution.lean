import LayerModel

namespace Ghost.Layers
variable {F R X : Type} {l : Level F R X} {o : Ops F}
variable {i : Nat} {d out : Digest F} {t n : F}

theorem stutter {s} (run : Steps o l i d t s out n)
    (off : s.map Prod.fst = List.replicate s.length (o.enc 0)) : out = d ∧ n = t := by
  induction run with
  | done => exact ⟨rfl,rfl⟩
  | more _ _ ih =>
    simp only [List.map_cons,List.length_cons,List.replicate_succ,List.cons.injEq] at off
    simpa only [off.1,takePrev,o.kill,o.zero] using ih off.2

theorem cut {last : List (F × X)}
    (off : last.map Prod.fst = List.replicate last.length (o.enc 0))
    {front : List (F × X)} (run : Steps o l i d t (front ++ last) out n) :
    Steps o l i d t front out n := by
  induction front generalizing i d t with
  | nil =>
    obtain ⟨rfl,rfl⟩ := stutter run off
    exact .done
  | cons item xs ih =>
    cases run with
    | more chk rest => exact .more chk (ih rest)

theorem selected {s cap p} (h : Ends o l p cap s) :
    ∃ m ≤ cap, s.map Prod.fst = pack o cap m ∧
      (s.take m).map Prod.fst = List.replicate (s.take m).length (o.enc 1) ∧
      Steps o l 0 p.first (o.enc 0) (s.take m) p.last p.count := by
  obtain ⟨len,rows,steps⟩ := h
  obtain ⟨m,le,shape⟩ := initial o rows
  rw [List.length_map,len] at le shape
  refine ⟨m,le,shape,?_,?_⟩
  · rw [List.map_take,shape,List.length_take,len,Nat.min_eq_left le,pack,
      List.take_left' (by simp)]
  · have off : (s.drop m).map Prod.fst = List.replicate (s.drop m).length (o.enc 0) := by
      rw [List.map_drop,shape,List.length_drop,len,pack,List.drop_left' (by simp)]
    apply cut off
    rwa [List.take_append_drop]

theorem activeExecution {s a width} {k : Input F R}
    (impl : Implements o k a width l)
    {count : Nat} (run : Steps o l i d (o.enc count) s out n)
    (ones : s.map Prod.fst = List.replicate s.length (o.enc 1))
    (fits : count + s.length * width < characteristic) :
    valid k a (emit l s) ∧ (emit l s).foldl k.absorb d = out ∧
      n = o.enc (count + (emit l s).length) := by
  induction s generalizing i d count with
  | nil =>
    cases run
    exact ⟨by simp [valid,emit],rfl,by simp [emit]⟩
  | cons head tail ih =>
    obtain ⟨b,x⟩ := head
    simp only [List.map_cons,List.length_cons,List.replicate_succ,List.cons.injEq] at ones
    have hb := ones.1
    subst b
    cases run with
    | more chk rest =>
      obtain ⟨ok,small,num,step⟩ := impl _ _ _ chk
      rw [List.length_cons,Nat.succ_mul] at fits
      rw [takeNext,o.left,num,o.total _ _ (by omega),step] at rest
      obtain ⟨scope,reach,total⟩ := ih rest ones.2 (by omega)
      change valid k a (l.part x ++ emit l tail) ∧ _ ∧ _
      refine ⟨appendValid k ok scope,?_,?_⟩
      · change (l.part x ++ emit l tail).foldl _ _ = _
        rwa [List.foldl_append]
      · change n = o.enc (count + (l.part x ++ emit l tail).length)
        rw [List.length_append, total]
        congr 1
        omega

theorem closed {s a width p cap} {k : Input F R}
    (impl : Implements o k a width l)
    (fits : cap * width < characteristic) (h : Ends o l p cap s) (bind : p.binding = a) :
    ∃ m ≤ cap, s.map Prod.fst = pack o cap m ∧
      Covers o k (cap * width) p (emit l (s.take m)) := by
  obtain ⟨m,le,shape,ones,run⟩ := selected h
  have bound : (s.take m).length * width ≤ cap * width := by
    rw [List.length_take,h.1]
    exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
  have len := emittedLength o k impl ones run
  obtain ⟨ok,reach,count⟩ := activeExecution impl run ones (by omega)
  rw [Nat.zero_add] at count
  exact ⟨m,le,shape,bind.symm ▸ ok,Nat.le_trans len bound,reach,count⟩

end Ghost.Layers

#print axioms Ghost.Layers.stutter
#print axioms Ghost.Layers.cut
#print axioms Ghost.Layers.selected
#print axioms Ghost.Layers.activeExecution
#print axioms Ghost.Layers.closed
