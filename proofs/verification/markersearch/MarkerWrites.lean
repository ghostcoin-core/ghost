import MarkerIndex

namespace Ghost.MarkerSearch
open Ghost.Quota

-- Project a successful block onto one marker kind. Intervening records
-- of other kinds leave this kind's pending cursor and search data intact.
def placements (cap : Nat) (s : Address) : Nat → List Address
  | 0 => []
  | n+1 => s :: placements cap (next cap s) n

def foldHints (h : Hint) (rows : List Address) :=
  rows.foldl (fun prev s => stage prev s.index s.position) h

theorem foldCons (h : Hint) (s : Address) (rows : List Address) :
    foldHints h (s::rows) = foldHints (stage h s.index s.position) rows := rfl

theorem keepIndex (h : Hint) (rows : List Address) :
    (foldHints h rows).index = h.index := by
  induction rows generalizing h with
  | nil => rfl
  | cons s ss ih =>
    rw [foldCons,ih]
    unfold stage
    split <;> rfl

theorem rolledPast (h : Hint) (cap n : Nat) (s : Address) (later : h.index < s.index) :
    foldHints h (placements cap s n) = h ∧
    ∀ i, Address.mk h.index i ∉ placements cap s n := by
  induction n generalizing s with
  | zero => simp [placements,foldHints]
  | succ n ih =>
    have more := ih (next cap s) (Nat.lt_of_lt_of_le later (nextMonotone cap s))
    have diff : s.index ≠ h.index := by omega
    have no : ∀ i, Address.mk h.index i ≠ s := by
      intro i equal
      have same := congrArg Address.index equal
      simp [← same] at diff
    rw [placements,foldCons]
    simp [stage,diff,more.1,no,more.2]

-- For a nonterminal starting index, all writes on that index form one
-- interval. Subsequent marker rollovers, even at the final index, cannot
-- come back to it.
theorem sameAddress (s : Address) (i : Nat) : Address.mk s.index i = s ↔ i = s.position := by
  cases s
  simp

theorem stagedSpan (cap n : Nat) (s : Address) (h : Hint) (same : s.index = h.index)
    (pos : s.position < cap) (beforeLast : s.index < maxHeight) :
    let endPos := min cap (s.position+(n+1))
    foldHints h (placements cap s (n+1)) = {h with after := endPos} ∧
    ∀ i, Address.mk s.index i ∈ placements cap s (n+1) ↔ s.position ≤ i ∧ i < endPos := by
  induction n generalizing s h with
  | zero =>
    dsimp only
    rw [placements,foldCons,placements]
    have limit : min cap (s.position+1) = s.position+1 := by omega
    refine ⟨by simp [foldHints,stage,same,limit],?_⟩
    intro i
    simp only [List.mem_singleton,sameAddress]
    omega
  | succ n ih =>
    dsimp only
    rw [placements,foldCons]
    have current : stage h s.index s.position = {h with after := s.position+1} := by simp [stage,same]
    rw [current]
    by_cases inside : s.position < cap-1
    · have nx : next cap s = ⟨s.index,s.position+1⟩ := by simp [next,inside]
      rw [nx]
      have part := ih ⟨s.index,s.position+1⟩ {h with after := s.position+1} same
        (by dsimp only; omega) beforeLast
      dsimp only at part
      have count : s.position+1+(n+1) = s.position+(n+1+1) := by omega
      rw [count] at part
      refine ⟨part.1,?_⟩
      intro i
      rw [List.mem_cons,part.2]
      rw [sameAddress]
      omega
    · have nx : next cap s = ⟨s.index+1,0⟩ := by simp [next,inside,beforeLast]
      rw [nx]
      have part := rolledPast {h with after := s.position+1} cap (n+1) ⟨s.index+1,0⟩
        (by simp [same])
      dsimp only at part
      have endPos : min cap (s.position+(n+1+1)) = s.position+1 := by omega
      rw [endPos]
      refine ⟨part.1,?_⟩
      intro i
      have absent := part.2 i
      rw [← same] at absent
      rw [List.mem_cons,or_iff_left absent]
      rw [sameAddress]
      omega

def applied (old : Lists) (number : Nat) (rows : List Address) : Lists :=
  fun index i => if ⟨index,i⟩ ∈ rows then .stored number else old index i

theorem typedWrites (old : Lists) (number : Nat) (rows : List Address)
    (word : typedLists old) (width : number ≤ maxHeight) :
    typedLists (applied old number rows) := by
  intro index i height value
  unfold applied at value
  split at value
  · cases value; exact width
  · exact word _ _ _ value

def remember (s : Address) (rows : List Address) := foldHints (start s.index s.position) rows

theorem writeView (old : Lists) (number cap n : Nat) (s : Address) (seen : List Nat)
    (pos : s.position < cap) (ordinary : s.index < maxHeight) :
    let rows := placements cap s (n+1)
    let h := remember s rows
    h.first = s.position ∧ bypass h s.index = false ∧ h.after ≤ cap ∧
      Updated (old s.index) (applied old number rows s.index) h seen := by
  dsimp only
  obtain ⟨exactHint,addresses⟩ :=
    stagedSpan cap n s (start s.index s.position) rfl pos ordinary
  unfold remember
  rw [exactHint]
  refine ⟨rfl,?_,Nat.min_le_left _ _,?_⟩
  · simp only [bypass,start,decide_eq_false_iff_not]
    omega
  constructor
  · dsimp only [start]
    omega
  · intro i write
    simp only [written,start,decide_eq_true_eq] at write
    simp [applied,(addresses i).mpr write,observe]
  · intro i _ noWrite
    simp only [written,start,decide_eq_false_iff_not] at noWrite
    simp [applied,mt (addresses i).mp noWrite]

theorem committed (old : Lists) (h : Hint) (number fuel cap n : Nat)
    (s : Address) (word : typedLists old) (ok : Ready h old fuel cap)
    (found : nextFree h old fuel cap = .slot s) :
    let rows := placements cap s (n+1)
    Ready (remember s rows) (applied old number rows) fuel cap := by
  obtain ⟨count,pos,_,idx⟩ := foundCount _ _ _ _ _ (Nat.zero_le _) found
  rw [originalIndexes _ _ _ _ word ok] at count
  dsimp only
  intro index active
  simp only [bypass,decide_eq_false_iff_not,remember,keepIndex,start] at active
  obtain ⟨same,ordinary⟩ : index = s.index ∧ s.index < maxHeight := by omega
  subst index
  obtain ⟨sameFirst,_,_,updated⟩ :=
    writeView old number cap n s (search (old s.index) maxHeight fuel 0 cap).positions pos ordinary
  refine ⟨old s.index,word _,?_,updated⟩
  rw [sameFirst]
  exact count

#print axioms foldCons
#print axioms keepIndex
#print axioms rolledPast
#print axioms sameAddress
#print axioms stagedSpan
#print axioms typedWrites
#print axioms writeView
#print axioms committed

end Ghost.MarkerSearch
