import StepExtension

namespace Ghost.HeaderStep

open Ghost.HeaderParse

def stored (s : State) (b : Block) := { s with held := b :: s.held }

def publish (s : State) (b : Block) : State × Added :=
  let inserted := stored s b
  if loses b.total s.tip.total then (inserted,.sideBranch)
  else if direct s.tip.id b.parent then ({ inserted with tip := b },.extended)
  else
    let keep := (Best.replacement (graph inserted) s.tip.route b.route).keep
    ({ inserted with tip := b },.reorganised (s.tip.route.length - keep) (b.route.length - keep))

theorem published_record (s : State) (b : Block) :
    (publish s b).1.held = b :: s.held := by
  unfold publish
  repeat' split
  all_goals first | rfl | contradiction

theorem published_tip (s : State) (b : Block) :
    (publish s b).1.tip = if b.total ≤ s.tip.total then s.tip else b := by
  unfold publish loses
  repeat' split
  all_goals first | rfl | contradiction

theorem published_total (s : State) (b : Block) :
    (publish s b).1.tip.total = max s.tip.total b.total := by
  rw [published_tip]
  split <;> omega

theorem published_side {s : State} {b : Block} :
    (publish s b).2 = .sideBranch ↔ b.total ≤ s.tip.total := by
  unfold publish loses
  repeat' split
  all_goals simp_all <;> omega

theorem published_extension {s : State} {b : Block} :
    (publish s b).2 = .extended ↔ s.tip.total < b.total ∧ s.tip.id = b.parent := by
  unfold publish loses direct
  repeat' split
  all_goals simp_all <;> omega

theorem published_fork {s : State} {b : Block} (wins : s.tip.total < b.total)
    (side : s.tip.id ≠ b.parent) :
    let keep := (Best.replacement (graph (stored s b)) s.tip.route b.route).keep
    (publish s b).2 = .reorganised (s.tip.route.length - keep) (b.route.length - keep) := by
  simp [publish,loses,direct,side,Nat.not_le.mpr wins]

def status : Best.Change → Added
  | .side => .sideBranch
  | .append => .extended
  | .replace old new => .reorganised old new

/-- Relate the route witnesses to the existing verified backward walk.
    The old route and parent route use the same immutable graph. -/
theorem selection {s : State} {p : Block} {h : Parsed} {total : Nat}
    (fresh : lookup s.held (name h) = none)
    (tip : lookup s.held s.tip.id = some s.tip)
    (last : s.tip.route.getLast? = some s.tip.id)
    (active : Best.Linked (graph (stored s (child p h total))) s.tip.route)
    (branch : Best.Child (graph (stored s (child p h total))) p.route (name h)) :
    let result := publish s (child p h total)
    let best := Best.admit (graph (stored s (child p h total))) s.tip.route p.route (name h)
    result.1.tip.route = best.active ∧ result.2 = status best.change := by
  let b := child p h total
  let g := graph (stored s b)
  have old : lookup (b :: s.held) s.tip.id = some s.tip := retained fresh tip
  have score : Best.score g s.tip.route = s.tip.total := by
    simp [Best.score,g,graph,last,stored,old]
  have value : g.work (name h) = total := by
    change ((lookup (b :: s.held) b.id).map Block.total).getD 0 = total
    rw [lookup_current]
    rfl
  have link : g.parent (name h) = parent h := by
    change ((lookup (b :: s.held) b.id).map Block.parent).getD 0 = parent h
    rw [lookup_current]
    rfl
  have chosen := Best.winner active branch
  rw [score,value] at chosen
  dsimp only
  constructor
  · rw [chosen,published_tip]
    simp only [child]
    split <;> simp_all <;> omega
  · by_cases lose : total ≤ s.tip.total
    · have rank : g.work (name h) ≤ Best.score g s.tip.route := by rw [score,value]; exact lose
      rw [(Best.stays rank p.route).2.1]
      exact published_side.mpr lose
    · have high : Best.score g s.tip.route < g.work (name h) := by rw [score,value]; omega
      by_cases directLink : s.tip.id = parent h
      · have equal := Best.sameLast active branch.branch
          (last.trans ((congrArg some (directLink.trans link.symm)).trans branch.parent.symm))
        have ext := (Best.extendsTip branch).2.1
        rw [← equal] at ext
        rw [← equal,ext]
        exact published_extension.mpr ⟨Nat.lt_of_not_ge lose,directLink⟩
      · have diff : s.tip.route.getLast? ≠ some (g.parent (name h)) := by simp [last,link,directLink]
        have fork := (Best.reorganises active branch high diff).2.1
        rw [fork]
        exact published_fork (Nat.lt_of_not_ge lose) directLink

#print axioms published_record
#print axioms published_tip
#print axioms published_total
#print axioms published_side
#print axioms published_extension
#print axioms published_fork
#print axioms selection

end Ghost.HeaderStep
