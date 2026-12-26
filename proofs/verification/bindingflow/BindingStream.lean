import BindingCached

namespace Ghost.BindingFlow.Sample

open Ghost.Registry (Binding Payment Authorized)

-- Check the observed digest at the same position as the order. The
-- nonce invariant will justify the ordinary order-to-digest lookup.
def observed (x : Observation) (w : Wire) : Payment :=
  payment (fun _ => w.computed) (active x w)

def direct (x : Observation) :=
  check x.network (nonces x) (entries x) &&
    decide (0 < x.payments.length) && decide (x.payments.length ≤ 65535) &&
    x.payments.all (fun w => Registry.check false (observed x w)) &&
    decide (x.bindings = x.payments.map (fun w => (observed x w).carried))

variable {x : Observation} {w : Wire}

theorem noLater {n : Nonces} {a : List Wire}
    (ok : valid x.network n ((w :: a).map (active x)))
    (t : Wire) (mem : t ∈ a) : w.order ≠ t.order := by
  obtain ⟨l,r,h⟩ := List.append_of_mem mem
  rw [h,List.map_cons,List.map_append,List.map_cons] at ok
  intro same
  have payer : (active x w).order.payer = (active x t).order.payer :=
    congrArg Order.payer same
  have bad := strictOrder (a := []) (b := l.map (active x)) (c := r.map (active x))
    (r := active x w) (t := active x t) ok payer
  exact Nat.lt_irrefl _ ((congrArg Order.nonce same) ▸
    (show w.order.nonce < t.order.nonce from bad))

theorem located {n : Nonces} {a : List Wire}
    (ok : valid x.network n (a.map (active x))) (mem : w ∈ a) :
    a.find? (fun t => decide (t.order = w.order)) = some w := by
  induction a generalizing n with
  | nil => simp at mem
  | cons t a ih =>
    rcases List.mem_cons.mp mem with first | tail
    · subst t
      simp
    · have diff := noLater ok w tail
      have rest := ih ok.2.2.2.2 tail
      simp [diff,rest]

theorem samePayment (ok : valid x.network (nonces x) (entries x)) (mem : w ∈ x.payments) :
    payment (digest x) (active x w) = observed x w := by
  have eq : digest x w.order = w.computed := by
    simp [digest,located (x := x) ok mem]
  simp [payment,observed,active,eq]

theorem snapshot (x : Observation) (w : Wire) :
    (root x).snapshot (observed x w).carried.account = (observed x w).recorded := by
  simp [root,observed,payment,active]

theorem directSound (ok : direct x = true) :
    Admitted (digest x) (reported x) x.network false (root x) (nonces x) (entries x) := by
  simp only [direct,Bool.and_eq_true,checkIff,decide_eq_true_eq,List.all_eq_true,
    Registry.exactKey] at ok
  obtain ⟨⟨⟨⟨order,positive⟩,short⟩,verified⟩,same⟩ := ok
  have linked : (entries x).map (payment (digest x)) = x.payments.map (observed x) := by
    rw [entries,List.map_map]
    exact List.map_congr_left (fun _ h => samePayment order h)
  refine ⟨?_,order⟩
  rw [linked]
  refine ⟨rfl,by simpa using positive,by simpa using short,?_,?_,?_⟩
  · exact same.trans (List.map_map.symm)
  · simp [reported,root]
  · intro p h
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp h
    exact ⟨verified t mem,snapshot x t⟩

theorem directComplete (ok : Admitted (digest x) (reported x) x.network false
    (root x) (nonces x) (entries x)) : direct x = true := by
  have cv := ok.covered
  have linked : (entries x).map (payment (digest x)) = x.payments.map (observed x) := by
    rw [entries,List.map_map]
    exact List.map_congr_left (fun _ h => samePayment ok.ordered h)
  rw [linked] at cv
  simp only [direct,Bool.and_eq_true,checkIff,decide_eq_true_eq,List.all_eq_true,Registry.exactKey]
  refine ⟨⟨⟨⟨ok.ordered,by simpa using cv.nonempty⟩,by simpa using cv.count⟩,?_⟩,?_⟩
  · intro t mem
    exact (cv.keys _ (List.mem_map_of_mem mem)).1
  · simpa [root,Function.comp_def] using cv.payload

theorem directExact (x : Observation) : direct x = permitted x := by
  apply Bool.eq_iff_iff.mpr
  rw [permitted,batchIff]
  exact ⟨directSound,directComplete⟩

theorem combined (first : direct x = true) (second : readback x = true) :
    Agrees x := by
  apply checked
  rw [compareRows,←directExact x,first,second]
  rfl

#print axioms noLater
#print axioms located
#print axioms samePayment
#print axioms snapshot
#print axioms directSound
#print axioms directComplete
#print axioms directExact
#print axioms combined

end Ghost.BindingFlow.Sample
