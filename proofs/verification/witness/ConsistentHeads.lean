import ShowChecked

namespace Ghost.Witness

-- Once the original source check passes, the only headers above the
-- selected height are the latest and possibly its checked parent.
def extensionIds (s : Source) (top : Nat) : List Id :=
  match current s top with
  | none => []
  | some h =>
    if h.height = top then []
    else if h.height = top + 1 then [h.hash]
    else [h.parent, h.hash]

theorem exactExtension {s : Source} {top tip : Nat}
    (ok : observed s top = some tip) :
    ∃ h, current s top = some h ∧ top + (extensionIds s top).length = h.height ∧
      (extensionIds s top).length ≤ lead ∧
      (∀ x y, extensionIds s top = [x, y] → ∃ m, s.middle = some m ∧
        m.checked = true ∧ m.parent = tip ∧ m.hash = x ∧ h.hash = y) := by
  obtain ⟨_, h, seenHead, _, linked⟩ := observedExact.mp ok
  refine ⟨h, seenHead, ?_⟩
  rcases linked with ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨eq,m,read,ok,_,parent,last⟩
  · simp [extensionIds,seenHead,eq,lead]
  · simp [extensionIds,seenHead,eq,lead]
  · simp [extensionIds,seenHead,eq,lead]
    exact ⟨m,read,ok,last,parent.symm⟩

-- Paths are in increasing height order. The shorter path may be a
-- proper prefix, but cannot disagree at any shared height.
def overlap : List Id → List Id → Bool
  | x :: xs, y :: ys => x == y && overlap xs ys
  | _, _ => true

theorem sameExtensions {a b : List Id} :
    overlap a b = true ↔ ∀ i x y : Nat, a[i]? = some x → b[i]? = some y → x = y := by
  induction a generalizing b with
  | nil => simp [overlap]
  | cons h t ih =>
    cases b with
    | nil => simp [overlap]
    | cons h' t' =>
      simp only [overlap,Bool.and_eq_true,beq_iff_eq,ih]
      constructor
      · rintro ⟨same,rest⟩ (_ | i) x y
        · simp [same]
          exact fun a b => a.symm.trans b
        · exact rest i x y
      · intro all
        exact ⟨all 0 h h' rfl rfl,fun i => all (i+1)⟩

def successive (time : Id → Nat) (limit : Nat) : Id → List Id → Bool
  | _, [] => true
  | p, x :: xs => decide (time p < time x ∧ time x ≤ limit) && successive time limit x xs

theorem freshExtension {t : Id → Nat} {limit p : Nat} {a : List Id}
    (ok : successive t limit p a = true) :
    (p :: a).Pairwise (fun x y => t x < t y) ∧ ∀ x ∈ a, t x ≤ limit := by
  induction a generalizing p with
  | nil => simp
  | cons x xs ih =>
    simp only [successive,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨lt,bound⟩,rest⟩ := ok
    obtain ⟨increases,within⟩ := ih rest
    refine ⟨List.pairwise_cons.mpr ⟨?_,increases⟩,?_⟩
    · intro y mem
      rcases List.mem_cons.mp mem with eq | later
      · exact eq ▸ lt
      · exact Nat.lt_trans lt ((List.pairwise_cons.mp increases).1 y later)
    · intro y mem
      rcases List.mem_cons.mp mem with eq | later
      · exact eq ▸ bound
      · exact within y later

def coherent (a b : List Id) (time : Id → Nat) (tip start finish : Nat) :=
  decide (start ≤ finish ∧ finish ≤ start + readSpan ∧ finish ≤ time tip + publicAge ∧
    time tip ≤ finish + drift ∧ a.length ≤ lead ∧ b.length ≤ lead) &&
  overlap a b && successive time (finish+drift) tip a && successive time (finish+drift) tip b

def reading (r : Report) (pair : Pair) (time : Id → Nat) (start finish : Nat) :=
  coherent (extensionIds pair.left r.top) (extensionIds pair.right r.top) time r.tip start finish

-- Check both sides of the transaction proof against the same selected
-- tip. The two observation intervals can have different start times.
def provisional (s : Best.Store) (a : Best.Path) (r : Report) (p : Best.Inclusion)
    (before after : Pair) (time : Id → Nat) (d start now retry delay sent : Nat) (verified : Bool) :=
  showChecked s a r p before after time d now delay sent verified &&
    reading r before time start now && reading r after time retry (now+delay)

variable {s : Best.Store} {a : Best.Path} {r : Report} {p : Best.Inclusion}
  {before after : Pair} {time : Id → Nat} {d start now retry delay sent : Nat} {verified : Bool}

theorem checkedOverlap
    (ok : provisional s a r p before after time d start now retry delay sent verified = true) :
    ∀ pair ∈ [before,after], ∀ i x y : Nat,
      (extensionIds pair.left r.top)[i]? = some x →
      (extensionIds pair.right r.top)[i]? = some y → x = y := by
  simp only [provisional,reading,coherent,Bool.and_eq_true] at ok
  intro pair mem
  simp at mem
  rcases mem with rfl | rfl
  · exact sameExtensions.mp ok.1.2.1.1.2
  · exact sameExtensions.mp ok.2.1.1.2

-- Observed children never add confirmations. Even a completed check
-- expires and cannot establish the result for a replacement branch.
theorem provisionalBound (link : Best.Linked s a)
    (ok : provisional s a r p before after time d start now retry delay sent verified = true) :
    verified = true ∧ p.block ∈ a ∧ Best.confirms s a p.block = some (r.top - p.position + 1) ∧
    start ≤ now ∧ now ≤ start + readSpan ∧ retry ≤ now+delay ∧
    now+delay ≤ retry + readSpan ∧ now+delay ≤ time r.tip + publicAge ∧
    (Best.settled s a chainId p = some true ↔ p.position+depth ≤ r.top) := by
  simp only [provisional,reading,coherent,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨was,⟨⟨⟨⟨s₁,s₂,_⟩,_⟩,_⟩,_⟩⟩,⟨⟨⟨⟨r₁,r₂,age,_⟩,_⟩,_⟩,_⟩⟩ := ok
  obtain ⟨yes,_,_,held,count⟩ := actualInclusion link was
  exact ⟨yes,held,count,s₁,s₂,r₁,r₂,age,depthForUse link was⟩

def checkPublicRow (row : List Nat × List Nat × Nat × Nat × Bool) :=
  let (a,b,start,finish,expected) := row
  coherent a b (· / 10) 10000 start finish == expected

theorem projectedReadings :
    publicAge = 330 ∧ readSpan = 30 ∧ publicCases.length = 20 ∧
    publicCases.all checkPublicRow = true := by decide +kernel

end Ghost.Witness

#print axioms Ghost.Witness.exactExtension
#print axioms Ghost.Witness.sameExtensions
#print axioms Ghost.Witness.freshExtension
#print axioms Ghost.Witness.checkedOverlap
#print axioms Ghost.Witness.provisionalBound
#print axioms Ghost.Witness.projectedReadings
