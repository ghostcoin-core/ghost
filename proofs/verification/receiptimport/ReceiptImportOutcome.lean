import ReceiptImportSplit
import ReceiptImportAncient
import ReceiptImportLive

namespace Ghost.ReceiptImport

def sized (xs : List Pair) := ∀ p ∈ xs, 0 < p.1.access.bytes

theorem stoppedFirst (c : Live) (tip : Key) (i : Nat) (skip : Bool) (b : Buffer)
    (p : Pair) (ps : List Pair) (stop : p.1.access.stopped = true) :
    liveLoop c tip i skip b (p :: ps) = fail .interrupted := by
  simp [liveLoop, stop]

theorem missingLive (c : Live) (tip : Key) (i : Nat) (skip : Bool) (b : Buffer)
    (p : Pair) (ps : List Pair) (go : p.1.access.stopped = false)
    (absent : p.1.access.header = false) :
    liveLoop c tip i skip b (p :: ps) = fail (.missing p.1.key) i := by
  simp [liveLoop, go, absent]

theorem noMoreSkips (c : Live) (tip : Key) (i : Nat) (b : Buffer)
    (p : Pair) (ps : List Pair) (go : p.1.access.stopped = false)
    (knownHeader : p.1.access.header = true) :
    liveLoop c tip i true b (p :: ps) =
      stage true b p (liveLoop c tip (i+1) true (nextBuffer (add b p)) ps) := by
  simp [liveLoop, go, knownHeader]

theorem liveFacts (c : Live) (offset : Nat) (p : Pair) (ps : List Pair) (sizes : sized (p :: ps)) :
    Facts c (ps.getLast?.getD p).1.key offset false {} (p :: ps)
      (report (writeLive c offset (p :: ps))) := by
  rw [writeLive]
  exact allLive _ _ _ _ _ _ (by simp) sizes

theorem prefixes (c : Live) (offset : Nat) (xs : List Pair) (sizes : sized xs) :
    let as := (writeLive c offset xs).actions
    ignored as <+: leading false xs ∧ staged as <+: todo false xs ∧
      bodies as = (staged as).map (fun p => p.1.key) ∧ committed as <+: staged as := by
  cases xs with
  | nil => exact ⟨⟨[], rfl⟩, ⟨[], rfl⟩, rfl, ⟨[], rfl⟩⟩
  | cons p ps =>
    have r := liveFacts c offset p ps sizes
    exact ⟨r.ignoredPrefix, r.stagedPrefix, r.bodyOrder, r.ackPrefix⟩

theorem completeLive (c : Live) (offset : Nat) (xs : List Pair) (sizes : sized xs)
    (done : (writeLive c offset xs).error = none) :
    let as := (writeLive c offset xs).actions
    ignored as = xs.takeWhile (fun p => p.1.access.known) ∧
    committed as = xs.dropWhile (fun p => p.1.access.known) ∧
    ignored as ++ committed as = xs := by
  cases xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p ps =>
    obtain ⟨a, x, d⟩ := (liveFacts c offset p ps sizes).complete done
    refine ⟨a, d.trans x, ?_⟩
    have final := d.trans x
    simp only [report] at a final
    rw [a, final]
    exact List.takeWhile_append_dropWhile

theorem liveHead (c : Live) (offset : Nat) (p : Pair) (ps : List Pair) (sizes : sized (p :: ps)) :
    let r := writeLive c offset (p :: ps)
    let k := (ps.getLast?.getD p).1.key
    published r.actions = [k] ↔ r.error = none ∧ canAdvance c.choice k := by
  have h := (liveFacts c offset p ps sizes).heads
  simp only [report] at h
  dsimp only
  rw [h]
  split <;> simp [snapshotOnly, *]

theorem localIndex (c : Live) (offset : Nat) (xs : List Pair) (sizes : sized xs) :
    let r := writeLive c offset xs
    origin offset xs r.index r.error := by
  cases xs with
  | nil => exact .inl rfl
  | cons p ps => exact (liveFacts c offset p ps sizes).index

theorem earlyValidation (c : Calls) (xs : List Pair) (i : Nat) (e : Fault)
    (bad : validate none 0 xs = some (i,e)) :
    guarded (run c xs) = ⟨i, some e, [.enter, .leave]⟩ := by
  rw [run, bad]
  rfl

theorem interruption (r next : Result) (stop : r.error = some .interrupted) :
    handle r next = ⟨0, none, r.actions⟩ := by
  rw [handle, stop]
  rfl

theorem otherError (r next : Result) (e : Fault) (bad : r.error = some e)
    (different : e ≠ .interrupted) : handle r next = r := by
  simp [handle, bad, different]

theorem validRun (c : Calls) (xs : List Pair) (valid : validate none 0 xs = none) :
    run c xs = handle (writeAncient c.ancient (ancientPart c.limit xs))
      (handle (writeLive c.live (ancientPart c.limit xs).length (livePart c.limit xs)) (ok [])) := by
  obtain ⟨cold,hot⟩ := splitSlices c.limit xs valid
  rw [run, valid]
  dsimp only
  rw [cold,hot,splitCount _ _ valid]

theorem ancientStops (c : Calls) (xs : List Pair) (valid : validate none 0 xs = none)
    (e : Fault) (bad : (writeAncient c.ancient (ancientPart c.limit xs)).error = some e) :
    let a := writeAncient c.ancient (ancientPart c.limit xs)
    run c xs = if e = .interrupted then ok a.actions else a := by
  simp [validRun c xs valid, handle, bad]

theorem liveFollows (c : Calls) (xs : List Pair) (valid : validate none 0 xs = none)
    (ready : (writeAncient c.ancient (ancientPart c.limit xs)).error = none) :
    let a := writeAncient c.ancient (ancientPart c.limit xs)
    let l := writeLive c.live (ancientPart c.limit xs).length (livePart c.limit xs)
    run c xs = before a.actions (handle l (ok [])) := by
  simp [validRun c xs valid, handle, ready]

theorem bothDone (c : Calls) (xs : List Pair) (valid : validate none 0 xs = none)
    (ready : (writeAncient c.ancient (ancientPart c.limit xs)).error = none)
    (done : (writeLive c.live (ancientPart c.limit xs).length (livePart c.limit xs)).error = none) :
    let a := writeAncient c.ancient (ancientPart c.limit xs)
    let l := writeLive c.live (ancientPart c.limit xs).length (livePart c.limit xs)
    guarded (run c xs) = ⟨0, none, .enter :: (a.actions ++ l.actions ++ [.leave])⟩ := by
  simp [liveFollows c xs valid ready, handle, done, before, ok, guarded]

theorem locatedPrefix (as bs : List Pair) (r : Result) (h : located as r) :
    located (as ++ bs) r := by
  rcases h with z | ⟨p,atP,absent,err⟩
  · exact .inl z
  have hidx : r.index < as.length := List.getElem?_eq_some_iff.mp atP |>.choose
  exact .inr ⟨p, by rw [List.getElem?_append_left hidx, atP], absent, err⟩

theorem locatedLive (as bs : List Pair) (r : Result)
    (h : origin as.length bs r.index r.error) : located (as ++ bs) r := by
  rcases h with z | ⟨prior,p,rest,eq,index,absent,err⟩
  · exact .inl z
  refine .inr ⟨p, ?_, absent, err⟩
  rw [index, eq, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem resultOrigin (c : Calls) (xs : List Pair) (sizes : sized (livePart c.limit xs))
    (valid : validate none 0 xs = none) : located xs (run c xs) := by
  have cut := cutover xs c.limit valid
  cases ready : (writeAncient c.ancient (ancientPart c.limit xs)).error with
  | some e =>
    rw [ancientStops c xs valid e ready]
    split
    · exact .inl rfl
    · have fromArchive := locatedPrefix _ (livePart c.limit xs) _ (ancientIndex c.ancient (ancientPart c.limit xs))
      rwa [cut] at fromArchive
  | none =>
    rw [liveFollows c xs valid ready]
    have fromLive := locatedLive (ancientPart c.limit xs) (livePart c.limit xs)
      (writeLive c.live (ancientPart c.limit xs).length (livePart c.limit xs))
      (localIndex c.live _ _ sizes)
    rw [cut] at fromLive
    unfold handle
    split
    · exact .inl rfl
    split
    · exact .inl rfl
    · exact fromLive

-- After validation the index refers to the original input, including
-- when a live error follows a successfully persisted archive prefix.
theorem nonzeroIndex (c : Calls) (xs : List Pair) (sizes : sized (livePart c.limit xs))
    (valid : validate none 0 xs = none) (nz : (run c xs).index ≠ 0) :
    let r := run c xs
    ∃ p, xs[r.index]? = some p ∧ p.1.access.header = false ∧
      r.error = some (.missing p.1.key) :=
  (resultOrigin c xs sizes valid).resolve_left nz

#print axioms stoppedFirst
#print axioms missingLive
#print axioms noMoreSkips
#print axioms liveFacts
#print axioms prefixes
#print axioms completeLive
#print axioms liveHead
#print axioms localIndex
#print axioms earlyValidation
#print axioms interruption
#print axioms otherError
#print axioms ancientStops
#print axioms liveFollows
#print axioms bothDone
#print axioms resultOrigin
#print axioms nonzeroIndex

#print axioms validRun
#print axioms locatedPrefix
#print axioms locatedLive

end Ghost.ReceiptImport
