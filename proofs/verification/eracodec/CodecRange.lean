import CodecValues
import CodecAccess

namespace Ghost.EraCodec

def backed (p : Page) (n : Nat) : Prop :=
  ∃ off, p.index n = .ok off ∧ (scan p.read off fields).error = none

theorem readyAt (p : Page) (n : Nat)
    (inside : contains p.start p.count n = true) (ok : backed p n) :
    ∃ s, arrive p n = .ready s := by
  obtain ⟨off,idx,done⟩ := ok
  simp [arrive, exhausted, inside, idx]
  unfold classify
  split
  · rename_i e bad
    rw [done] at bad
    cases bad
  · exact ⟨_, rfl⟩

theorem terminalMax (p : Page) (typed : Bool) (old : Option (Streams Decoder))
    (last : p.start + p.count = modulus) (pos : 0 < p.count) (limit : p.count ≤ 8192)
    (ok : backed p (modulus-1)) :
    wrappedArrival p (modulus-1) = .ending ∧
    (∃ s, observe (step typed old (modulus-1) (arrive p (modulus-1))) =
        ⟨true,0,modulus-1,none,some s⟩) ∧
    observe (step typed old 0 (arrive p 0)) = ⟨false,0,modulus-1,none,none⟩ := by
  have inside : p.start ≤ modulus-1 := by omega
  have bound : modulus-1 < modulus := by decide
  have oldEnd := (lastDifference _ _ _ last inside bound).1
  obtain ⟨s,ready⟩ := readyAt p _ ((exactMembership _ _ _).2 ⟨inside,by omega⟩) ok
  have finalStop := stopAtEnd _ _ limit (Nat.le_of_eq last)
  rw [last,Nat.mod_self] at finalStop
  have stop : arrive p 0 = .ending := by simp [arrive, finalStop]
  refine ⟨by simp [wrappedArrival, oldEnd], ?_, ?_⟩
  · rw [ready, sameStep]
    exact ⟨s.map (fun src => visible (fresh src)), rfl⟩
  · rw [stop]
    have endNumber : number 0 = modulus-1 := by decide
    simp [observe,step,endNumber,reported]

def visibleRecord (s : Streams Nat) := s.map (fun src => visible (fresh src))

-- A successful record supplies all four bounded sections. The consumer
-- chooses its row type and gives the decoding result for these sections.
def yieldsRow {α : Type} (p : Page) (n : Nat)
    (decode : Nat → Streams Start → Option α) (row : Nat → α) : Prop :=
  backed p n ∧ ∀ s, arrive p n = .ready s → decode n (visibleRecord s) = some (row n)

theorem rowsFrom {α : Type} (p : Page) (decode : Nat → Streams Start → Option α)
    (row : Nat → α) (consume : Streams Decoder → Streams Decoder)
    (limit : p.count ≤ 8192) (fits : p.start + p.count ≤ modulus)
    (ok : ∀ i, i < p.count → yieldsRow p (p.start+i) decode row)
    (i rest : Nat) (balance : i + rest = p.count) :
    collect decode (reference ((p.start+i)%modulus) (List.replicate (rest+1) ⟨p,consume⟩)) =
      some ((List.range' (p.start+i) rest).map row) := by
  induction rest generalizing i with
  | zero =>
    have finish := stopAtEnd _ _ limit fits
    have stop : arrive p ((p.start+p.count)%modulus) = .ending := by simp [arrive, finish]
    simp only [Nat.add_zero] at balance
    subst i
    rw [List.replicate_succ, reference, ←sameArrival, stop]
    rfl
  | succ rest ih =>
    have bounded : p.start+i < modulus := by omega
    have inside := (exactMembership p.start p.count (p.start+i)).2 ⟨by omega,by omega⟩
    obtain ⟨read,decoded⟩ := ok i (by omega)
    obtain ⟨s,ready⟩ := readyAt _ _ inside read
    have value := decoded s ready
    have tail := ih (i+1) (by omega)
    rw [Nat.mod_eq_of_lt bounded, List.replicate_succ, reference, ←sameArrival, ready]
    have rowNumber := position _ bounded
    rw [List.range'_succ, List.map_cons]
    change (do
      let x ← decode (number (advance (p.start+i))) (visibleRecord s)
      let xs ← collect decode (reference (advance (p.start+i)) (List.replicate (rest+1) ⟨p,consume⟩))
      pure (x::xs)) = _
    rw [rowNumber, value]
    simp only [advance, Nat.add_assoc] at tail ⊢
    rw [tail]
    rfl

theorem exactRows {α : Type} (p : Page) (typed : Bool)
    (decode : Nat → Streams Start → Option α) (row : Nat → α)
    (consume : Streams Decoder → Streams Decoder)
    (bytes : Int) (bounded : p.start < modulus) (valid : admitted bytes p.start p.count = true)
    (ok : ∀ i, i < p.count → yieldsRow p (p.start+i) decode row) :
    collect decode (run typed none p.start (List.replicate (p.count+1) ⟨p,consume⟩)) =
      some ((List.range' p.start p.count).map row) := by
  obtain ⟨_,limit,_,fits⟩ := (exactMetadata _ _ _ bounded).1 valid
  rw [sameTrace]
  simpa only [Nat.add_zero,Nat.mod_eq_of_lt bounded] using
    rowsFrom p decode row consume limit fits ok 0 p.count (Nat.zero_add _)

theorem exactHeights (p : Page) (typed : Bool) (consume : Streams Decoder → Streams Decoder)
    (bytes : Int) (bounded : p.start < modulus) (valid : admitted bytes p.start p.count = true)
    (ok : ∀ i, i < p.count → backed p (p.start+i)) :
    collect (fun n _ => some n) (run typed none p.start (List.replicate (p.count+1) ⟨p,consume⟩)) =
      some (List.range' p.start p.count) := by
  simpa using exactRows p typed (fun n _ => some n) id consume bytes bounded valid
    (fun i hi => ⟨ok i hi, fun _ _ => rfl⟩)

def archivePage (a : Archive) (e : Failures) (m : Metadata) (read : Read) : Page :=
  ⟨m.start, m.count, readOffset a e m, read⟩

-- The index must designate readable sections for every block. The
-- arithmetic and the terminating call follow from the metadata guards.
theorem archiveHeights (a : Archive) (e : Failures) (m : Metadata) (read : Read)
    (typed : Bool) (consume : Streams Decoder → Streams Decoder)
    (opened : readMetadata a e = .ok m) (bounded : m.start < modulus)
    (backing : ∀ i, i < m.count → ∃ off,
      a.offset (indexWord m.bytes m.start m.count (m.start+i)) = .ok (off-indexBase m.bytes m.count) ∧
      0 ≤ off ∧ off+8 ≤ indexBase m.bytes m.count ∧ (scan read off fields).error = none) :
    collect (fun n _ => some n)
      (run typed none m.start (List.replicate (m.count+1) ⟨archivePage a e m read,consume⟩)) =
      some (List.range' m.start m.count) := by
  obtain ⟨_,_,_,valid⟩ := (metadataSuccess a e m).1 opened
  apply exactHeights (archivePage a e m read) typed consume m.bytes bounded valid
  intro i hi
  change i < m.count at hi
  obtain ⟨off,slot,lo,high,done⟩ := backing i hi
  refine ⟨off, ?_, done⟩
  exact (offsetSuccess a e m (m.start+i) off).2 ⟨⟨by omega, by omega⟩,slot,lo,high⟩

-- Old and corrected readers agree for any number of calls on an ordinary
-- range. Per-call reads can vary, including retries after file errors.
def previousRun (n : Nat) : List Call → List Output
  | [] => []
  | c::cs =>
    let out := original n (wrappedArrival c.page n)
    out :: previousRun out.next cs

theorem ordinaryRun (start count n : Nat) (typed : Bool) (old : Option (Streams Decoder))
    (cs : List Call) (stable : ∀ c ∈ cs, c.page.start = start ∧ c.page.count = count)
    (initial : start ≤ n) (ordinary : start+count < modulus) :
    run typed old n cs = previousRun n cs := by
  rw [sameTrace]
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨s,k⟩ := stable c (by simp)
    have same : referenceArrival c.page n = wrappedArrival c.page n := by
      rw [←sameArrival]
      exact ordinaryArrival _ _ (by omega) (by omega)
    have next : start ≤ (original n (referenceArrival c.page n)).next := by
      by_cases stop : n < c.page.start ∨ c.page.start+c.page.count ≤ n
      · simpa [referenceArrival,stop,original] using initial
      · have fits : n+1 < modulus := by omega
        cases referenceArrival c.page n <;>
          simp only [original, show 2^64 = modulus from rfl, Nat.mod_eq_of_lt fits] <;> omega
    rw [reference, previousRun, ←same]
    rw [ih _ (fun d h => stable d (by simp [h])) next]

#print axioms readyAt
#print axioms terminalMax
#print axioms rowsFrom
#print axioms exactRows
#print axioms exactHeights
#print axioms archiveHeights
#print axioms ordinaryRun

end Ghost.EraCodec
