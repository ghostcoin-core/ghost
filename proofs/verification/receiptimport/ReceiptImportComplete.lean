import ReceiptImportOutcome

namespace Ghost.ReceiptImport

-- The caller may supply extra groups. Only same-index pairs reach the body.
theorem extraGroups (bs : List Block) (rs extra : List Group) (enough : bs.length ≤ rs.length) :
    bs.zip (rs ++ extra) = bs.zip rs := by
  induction bs generalizing rs with
  | nil => simp
  | cons b bs ih =>
    cases rs with
    | nil => simp at enough
    | cons r rs =>
      simp at enough
      simp [ih _ enough]

theorem extraCall (c : Calls) (bs : List Block) (rs extra : List Group)
    (enough : bs.length ≤ rs.length) : call c bs (rs ++ extra) = call c bs rs := by
  have more : bs.length ≤ (rs ++ extra).length := by simp; omega
  rw [callShape c bs rs enough, callShape c bs _ more, extraGroups bs rs extra enough]

-- Even an early validation failure or a missing group reports an
-- in-range original index when the input contains at least one block.
theorem indexBound (c : Calls) (xs : List Pair) (nonempty : xs ≠ [])
    (sizes : sized (livePart c.limit xs)) : (run c xs).index < xs.length := by
  cases valid : validate none 0 xs with
  | some z =>
    obtain ⟨i,e⟩ := z
    have := (validationIndex xs none 0 i e valid).2
    rw [run,valid]
    simp only [fail]
    omega
  | none =>
    rcases resultOrigin c xs sizes valid with zero | ⟨p,h,_⟩
    · rw [zero]
      exact List.length_pos_iff.mpr nonempty
    · exact (List.getElem?_eq_some_iff.mp h).choose

theorem callBound (c : Calls) (bs : List Block) (rs : List Group) (nonempty : bs ≠ [])
    (sizes : sized (livePart c.limit (bs.zip rs))) :
    (call c bs rs).index < bs.length := by
  by_cases enough : bs.length ≤ rs.length
  · have len : (bs.zip rs).length = bs.length := by simp [Nat.min_eq_left enough]
    have nz : bs.zip rs ≠ [] :=
      List.ne_nil_of_length_pos (len.symm ▸ List.length_pos_iff.mpr nonempty)
    rw [callShape c bs rs enough]
    exact Nat.lt_of_lt_of_eq (indexBound _ _ nz sizes) len
  · have short := Nat.lt_of_not_ge enough
    rw [shortCall _ _ _ short]
    exact short

def archive (as : List Event) := as.flatMap fun e =>
  match e with
  | .freeze rs => rs.map Frozen.pair
  | _ => []

def genesisPrefix (c : Ancient) : List Pair → List Pair
  | [] => []
  | p :: _ => if seed c p then [(c.genesis, [])] else []

def tips : List Pair → List Key
  | [] => []
  | p :: ps => [(ps.getLast?.getD p).1.key]

def selected (c : Choice) : List Pair → List Key
  | [] => []
  | p :: ps => published (updateHead c (ps.getLast?.getD p).1.key).actions

theorem ancientTrace (c : Ancient) (xs : List Pair)
    (ready : (writeAncient c xs).error = none) :
    let as := (writeAncient c xs).actions
    archive as = genesisPrefix c xs ++ xs ∧ ignored as = [] ∧ committed as = [] ∧
    published as = tips xs := by
  cases xs with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons p ps =>
    obtain ⟨done, advancedHead, _⟩ := (ancientSuccessIff c p ps _ rfl).mp ready
    rw [acceptedHead c p ps _ rfl done advancedHead]
    cases h : seed c p <;>
      simp [seedActions, checkpoint, genesisWrite, h, advanced _ _ advancedHead, tips, genesisPrefix,
        archive, ignored, committed, published, frozenPairs]

theorem headArchive (c : Choice) (tip : Key) : archive (updateHead c tip).actions = [] := by
  unfold updateHead
  split
  · rfl
  · dsimp only
    split
    · split <;> rfl
    · rfl

theorem liveArchive (c : Live) (tip : Key) (i : Nat) (skip : Bool) (b : Buffer) (xs : List Pair) :
    archive (liveLoop c tip i skip b xs).actions = [] := by
  induction xs generalizing i skip b with
  | nil =>
    rw [liveLoop, finish]
    split
    · cases h : c.lastError
      · exact headArchive _ _
      · rfl
    · exact headArchive _ _
  | cons p ps ih =>
    rw [liveLoop]
    split
    · rfl
    split
    · rfl
    split
    · exact ih _ _ _
    · cases h : full (add b p) <;> cases err : p.1.access.flushError <;> cases skip <;>
        simp only [stage, h, err, Bool.false_eq_true, ↓reduceIte, flushed, failedBatch] <;>
        first | rfl | exact ih _ _ _

theorem liveTrace (c : Live) (offset : Nat) (xs : List Pair) (sizes : sized xs)
    (done : (writeLive c offset xs).error = none) :
    let as := (writeLive c offset xs).actions
    archive as = [] ∧ ignored as ++ committed as = xs ∧ published as = selected c.choice xs := by
  refine ⟨?_, (completeLive c offset xs sizes done).2.2, ?_⟩
  · cases xs with
    | nil => rfl
    | cons p ps => exact liveArchive _ _ _ _ _ _
  · cases xs with
    | nil => rfl
    | cons p ps =>
      have h := (liveFacts c offset p ps sizes).heads
      simpa [report, done] using h

theorem joinedTrace (a b : List Event) :
    let as := Event.enter :: (a ++ b ++ [.leave])
    archive as = archive a ++ archive b ∧ ignored as = ignored a ++ ignored b ∧
    committed as = committed a ++ committed b ∧ published as = published a ++ published b := by
  simp [archive, ignored, committed, published]

-- With success in both phases the operations account for every original
-- pair, in order and including multiplicities. The optional extra pair is
-- exactly the standalone genesis write. The final live vote can still lose.
theorem completeImport (c : Calls) (xs : List Pair) (sizes : sized (livePart c.limit xs))
    (valid : validate none 0 xs = none)
    (ready : (writeAncient c.ancient (ancientPart c.limit xs)).error = none)
    (done : (writeLive c.live (ancientPart c.limit xs).length (livePart c.limit xs)).error = none) :
    let r := guarded (run c xs)
    r.index = 0 ∧ r.error = none ∧
    archive r.actions ++ ignored r.actions ++ committed r.actions =
      genesisPrefix c.ancient (ancientPart c.limit xs) ++ xs ∧
    published r.actions = tips (ancientPart c.limit xs) ++ selected c.live.choice (livePart c.limit xs) := by
  obtain ⟨a, h, j, k⟩ := ancientTrace _ _ ready
  obtain ⟨b, m, n⟩ := liveTrace _ _ _ sizes done
  obtain ⟨ar, ig, co, pub⟩ := joinedTrace
    (writeAncient c.ancient (ancientPart c.limit xs)).actions
    (writeLive c.live (ancientPart c.limit xs).length (livePart c.limit xs)).actions
  rw [bothDone c xs valid ready done]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · dsimp only
    rw [ar, ig, co, a, b, h, j, List.append_nil, List.nil_append, List.nil_append,
      List.append_assoc, m, List.append_assoc, cutover xs c.limit valid]
  · dsimp only
    rw [pub, k, n]

#print axioms extraGroups
#print axioms extraCall
#print axioms indexBound
#print axioms ancientTrace
#print axioms headArchive
#print axioms liveArchive
#print axioms liveTrace
#print axioms joinedTrace
#print axioms completeImport

#print axioms callBound

end Ghost.ReceiptImport
