import RefreshRange

namespace Ghost.Recovery

variable {s t u : Boundary} {xs ys : List Block}

theorem snoc (h : Linked s (xs ++ [b]) t) :
    ∃ a, Linked s xs a ∧ next a b ∧ b.atBlock = t := by
  obtain ⟨a,prefixPath,last⟩ := splitAt h
  cases last with
  | step edge final =>
    cases final
    exact ⟨a,prefixPath,edge,rfl⟩

theorem retreat {a b : Boundary} {z : Block}
    (l : next a z) (r : next b z) : a = b := by
  obtain ⟨x,j⟩ := l
  obtain ⟨y,k⟩ := r
  cases a
  cases b
  simp only at x j y k
  congr 1
  · omega
  · exact j.symm.trans k

theorem reverseSteps {P : List Block → Prop} (xs : List Block) (empty : P [])
    (add : ∀ xs x, P xs → P (xs ++ [x])) : P xs := by
  suffices h : ∀ ys : List Block, P ys.reverse by simpa using h xs.reverse
  intro ys
  induction ys with
  | nil => exact empty
  | cons x ys ih => rw [List.reverse_cons]; exact add _ x ih

-- Includes receipt-root binding for the decoded entries. Only compared
-- blocks in the two accepted histories have to satisfy this condition.
def bound (xs ys : List Block) :=
  ∀ x ∈ xs, ∀ y ∈ ys, x.atBlock = y.atBlock → x = y

theorem uniqueTail (left : Linked s xs t) (right : Linked u ys t)
    (same : s.height = u.height) (bind : bound xs ys) : s = u ∧ xs = ys := by
  have size : xs.length = ys.length := by have := covers left; have := covers right; omega
  induction xs using reverseSteps generalizing ys t with
  | empty =>
    have eq : ys = [] := List.eq_nil_of_length_eq_zero size.symm
    subst ys
    cases left
    cases right
    exact ⟨rfl,rfl⟩
  | add xs x ih =>
    induction ys using reverseSteps with
    | empty => simp at size
    | add ys y _ =>
      obtain ⟨a,p,l,one⟩ := snoc left
      obtain ⟨b,q,r,two⟩ := snoc right
      have eq := bind x (by simp) y (by simp) (one.trans two.symm)
      subst y
      have common := retreat l r
      subst b
      have smaller : bound xs ys := fun c hc d hd =>
        bind c (List.mem_append_left _ hc) d (List.mem_append_left _ hd)
      have len : xs.length = ys.length := by simpa using size
      obtain ⟨initial,parts⟩ := ih p q smaller len
      exact ⟨initial,by rw [parts]⟩

def logs (xs : List Block) := xs.flatMap Block.entries

theorem joins (xs ys : List Block) : logs (xs ++ ys) = logs xs ++ logs ys := by
  simp [logs]

def rewind (prior : Spends) (xs : List Block) (n : Nat) :=
  (prior ++ logs xs).take n

theorem interrupted (prior : Spends) (xs : List Block) :
    rewind prior xs prior.length = prior := List.take_left

theorem savedPrefix (prior : Spends) (xs ys : List Block) :
    rewind prior (xs ++ ys) (prior ++ logs xs).length = prior ++ logs xs := by
  rw [rewind,joins,← List.append_assoc,List.take_left]

theorem afterReplacement (prior : Spends) (xs ys zs : List Block) :
    rewind prior (xs ++ ys) (prior ++ logs xs).length ++ logs zs =
    prior ++ logs (xs ++ zs) := by
  rw [savedPrefix,joins,List.append_assoc]

theorem sameAsReplay {prefixPath suffix : List Block}
    (all : Linked s xs t) (before : Linked s prefixPath u) (recent : Linked u suffix t)
    (auth : bound xs (prefixPath ++ suffix)) :
    logs xs = logs prefixPath ++ logs suffix := by
  rw [(uniqueTail all (splice before recent) rfl auth).2,joins]

end Ghost.Recovery

#print axioms Ghost.Recovery.snoc
#print axioms Ghost.Recovery.retreat
#print axioms Ghost.Recovery.reverseSteps
#print axioms Ghost.Recovery.uniqueTail
#print axioms Ghost.Recovery.joins
#print axioms Ghost.Recovery.interrupted
#print axioms Ghost.Recovery.savedPrefix
#print axioms Ghost.Recovery.afterReplacement
#print axioms Ghost.Recovery.sameAsReplay
