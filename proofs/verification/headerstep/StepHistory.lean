import StepAdd

namespace Ghost.HeaderStep

open Ghost.HeaderParse

variable {c : Inputs} {check : Bool} {s next : State} {h : Parsed} {a : Added}

theorem held_after (ok : add c check s h = .ok (next,a)) :
    ∃ b, lookup next.held (name h) = some b := by
  rcases add_exact.mp ok with ⟨known,pair⟩|⟨p,total,_,update⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    exact Option.isSome_iff_exists.mp known
  · rw [← show (publish s (child p h total)).1 = next from congrArg Prod.fst update,published_record]
    exact ⟨_,lookup_current s.held (child p h total)⟩

theorem keep_prior {i : Nat} {b : Block}
    (ok : add c check s h = .ok (next,a)) (held : lookup s.held i = some b) :
    lookup next.held i = some b := by
  rcases add_exact.mp ok with ⟨_,pair⟩|⟨p,total,ready,update⟩
  · rw [← (Prod.mk.inj pair).1,held]
  · rw [← show (publish s (child p h total)).1 = next from congrArg Prod.fst update,published_record]
    exact retained ready.1 held

theorem tip_progress (ok : add c check s h = .ok (next,a)) : s.tip.total ≤ next.tip.total := by
  rcases add_exact.mp ok with ⟨_,pair⟩|⟨p,total,_,update⟩
  · exact (Prod.mk.inj pair).1 ▸ Nat.le_refl _
  · rw [← show (publish s (child p h total)).1 = next from congrArg Prod.fst update,published_total]
    exact Nat.le_max_left _ _

theorem fresh_record (ok : add c check s h = .ok (next,a)) (fresh : a ≠ .alreadyHeld) :
    ∃ p total, Ready c check s h p total ∧
      next.held = child p h total :: s.held ∧
      lookup next.held (name h) = some (child p h total) ∧
      next.tip.total = max s.tip.total total := by
  rcases add_exact.mp ok with ⟨_,pair⟩|⟨p,total,ready,update⟩
  · exact False.elim (fresh (Prod.mk.inj pair).2.symm)
  · refine ⟨p,total,ready,?_⟩
    rw [← show (publish s (child p h total)).1 = next from congrArg Prod.fst update,
      published_record,published_total]
    exact ⟨rfl,lookup_current _ (child p h total),rfl⟩

theorem raw_record {d : Digest} {raw : Bytes}
    (ok : addBytes d c check s raw = .ok (next,a)) (fresh : a ≠ .alreadyHeld) :
    ∃ b p, lookup next.held (integer (d raw)) = some b ∧
      b.raw = raw ∧ lookup s.held b.parent = some p ∧
      b.number = p.number + 1 ∧ p.time < b.time ∧ b.time < 2^63 ∧ b.time ≤ c.now + c.drift ∧
      b.total = p.total + c.required b.number b.time ∧ b.total ≤ Clock.maxValue := by
  obtain ⟨vs,_,step⟩ := raw_exact.mp ok
  obtain ⟨p,total,ready,_,hit,_⟩ := fresh_record step fresh
  obtain ⟨_,parentHit,⟨number,_,time,cap,_,sum,bound⟩,_,clock⟩ := ready
  exact ⟨_,p,hit,rfl,parentHit,number,time,cap,clock,sum,bound⟩

theorem selected_child {p : Block} {total : Nat}
    (ok : Ready c check s h p total) (positive : 0 < threshold c h)
    (last : p.route.getLast? = some p.id)
    (linked : Best.Linked (graph (stored s (child p h total))) p.route) :
    Best.Child (graph (stored s (child p h total))) p.route (name h) := by
  let b := child p h total
  let g := graph (stored s b)
  have known : lookup (b :: s.held) p.id = some p := by
    rw [lookup_id ok.2.1]
    exact retained ok.1 ok.2.1
  have hit : lookup (b :: s.held) (name h) = some b := lookup_current _ b
  have previous : g.number p.id = p.number := by simp [g,graph,stored,known]
  have work : Best.score g p.route = p.total := by simp [Best.score,g,graph,last,stored,known]
  have n : g.number (name h) = h.fields.number := by
    simp only [g,graph,stored,hit,Option.map_some,Option.getD_some]
    rfl
  have weight : g.work (name h) = total := by
    simp only [g,graph,stored,hit,Option.map_some,Option.getD_some]
    rfl
  have toParent : g.parent (name h) = parent h := by
    simp only [g,graph,stored,hit,Option.map_some,Option.getD_some]
    rfl
  refine ⟨linked,?_,?_,?_⟩
  · rw [toParent,last,lookup_id ok.2.1]
  · rw [n,ok.2.2.1.1,← previous,Best.lastNumber linked last]
  · have delta := ok.2.2.1.2.2.2.2.2.1
    rw [work,weight]
    omega

#print axioms held_after
#print axioms keep_prior
#print axioms tip_progress
#print axioms fresh_record
#print axioms raw_record
#print axioms selected_child

end Ghost.HeaderStep
