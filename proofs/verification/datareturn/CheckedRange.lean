import RefreshHistory

namespace Ghost.Recovery

/-- Inputs after header decoding. The optional hash at a height can be
    missing outside the checked tail. The exact tip is always required. -/
structure Selection where
  tip : Boundary
  hashAt : Nat → Option Nat
  valid : Block → Bool

def consistent (c : Selection) (v : Boundary) :=
  v.height ≤ c.tip.height ∧ ∀ h, c.hashAt v.height = some h → h = v.hash

def compatible (c : Selection) (v : Boundary) :=
  decide (v.height ≤ c.tip.height) && (c.hashAt v.height).all (· == v.hash)

def visit (c : Selection) (v : Boundary) : List Block → Bool
  | [] => v == c.tip
  | b :: bs =>
    b.atBlock.height == v.height + 1 && b.parent == v.hash &&
      compatible c b.atBlock && c.valid b && visit c b.atBlock bs

def accept (c : Selection) (v : Boundary) (xs : List Block) :=
  compatible c v && visit c v xs

variable {s t : Boundary} {c : Selection} {xs : List Block}

theorem compatIff : compatible c s = true ↔ consistent c s := by
  cases h : c.hashAt s.height <;> simp [compatible,consistent,h]

theorem visitIff : visit c s xs = true ↔
    Linked s xs c.tip ∧ ∀ b ∈ xs, consistent c b.atBlock ∧ c.valid b = true := by
  induction xs generalizing s with
  | nil =>
    simp only [visit,beq_iff_eq]
    constructor
    · intro eq; rw [eq]; exact ⟨.empty _,by simp⟩
    · rintro ⟨linked,_⟩; cases linked; rfl
  | cons b xs ih =>
    simp only [visit,Bool.and_eq_true,beq_iff_eq,compatIff,ih]
    constructor
    · rintro ⟨⟨⟨⟨step,parent⟩,ok⟩,good⟩,tail,rest⟩
      refine ⟨.step ⟨step,parent⟩ tail,?_⟩
      intro e mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨ok,good⟩
      exact rest e m
    · rintro ⟨linked,all⟩
      cases linked with
      | step first tail =>
        obtain ⟨ok,good⟩ := all _ List.mem_cons_self
        exact ⟨⟨⟨first,ok⟩,good⟩,tail,fun e m => all _ (List.mem_cons_of_mem _ m)⟩

theorem acceptIffRange : accept c s xs = true ↔
    consistent c s ∧ Linked s xs c.tip ∧ ∀ b ∈ xs, consistent c b.atBlock ∧ c.valid b = true := by
  rw [accept,Bool.and_eq_true,compatIff,visitIff]

theorem noWrap (ok : accept c s xs = true) (small : c.tip.height < 2^64) :
    s.height + xs.length < 2^64 := by
  rwa [←covers (acceptIffRange.mp ok).2.1]

theorem exactTip (ok : accept c s xs = true) (i : Nat) (hi : i < xs.length)
    {h} (known : c.hashAt (s.height+i+1) = some h) : xs[i].atBlock.hash = h := by
  obtain ⟨_,path,all⟩ := acceptIffRange.mp ok
  rw [←reaches path i hi] at known
  exact ((all _ (List.getElem_mem hi)).1.2 h known).symm

theorem prefixRequired (bad : c.hashAt s.height = some h) (diff : h ≠ s.hash) :
    accept c s xs = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact diff ((acceptIffRange.mp ok).1.2 _ bad)

theorem refreshWork (ok : accept c s xs = true)
    (prior : Nat) (old : prior = s.height + 2) (grow : prior ≤ c.tip.height) :
    xs.length = 2 + extension prior c.tip.height :=
  newest (acceptIffRange.mp ok).2.1 prior old grow

theorem correctReplay {all prefixPath : List Block}
    (full : accept c t all = true) (before : Linked t prefixPath s)
    (update : accept c s xs = true) (auth : bound all (prefixPath ++ xs)) :
    logs all = logs prefixPath ++ logs xs :=
  sameAsReplay (acceptIffRange.mp full).2.1 before (acceptIffRange.mp update).2.1 auth

end Ghost.Recovery

#print axioms Ghost.Recovery.compatIff
#print axioms Ghost.Recovery.visitIff
#print axioms Ghost.Recovery.acceptIffRange
#print axioms Ghost.Recovery.noWrap
#print axioms Ghost.Recovery.exactTip
#print axioms Ghost.Recovery.prefixRequired
#print axioms Ghost.Recovery.refreshWork
#print axioms Ghost.Recovery.correctReplay
