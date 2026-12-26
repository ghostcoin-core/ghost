import ReceiptImportInput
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

theorem liveFacts (c : Live) (p : Pair) (ps : List Pair) (sizes : sized (p :: ps)) :
    Facts c (ps.getLast?.getD p).1.key 0 false {} (p :: ps)
      (report (writeLive c (p :: ps))) := by
  rw [writeLive]
  exact allLive _ _ _ _ _ _ (by simp) sizes

theorem prefixes (c : Live) (xs : List Pair) (sizes : sized xs) :
    let as := (writeLive c xs).actions
    ignored as <+: leading false xs ∧ staged as <+: todo false xs ∧
      bodies as = (staged as).map (fun p => p.1.key) ∧ committed as <+: staged as := by
  cases xs with
  | nil => exact ⟨⟨[], rfl⟩, ⟨[], rfl⟩, rfl, ⟨[], rfl⟩⟩
  | cons p ps =>
    have r := liveFacts c p ps sizes
    exact ⟨r.ignoredPrefix, r.stagedPrefix, r.bodyOrder, r.ackPrefix⟩

theorem completeLive (c : Live) (xs : List Pair) (sizes : sized xs)
    (done : (writeLive c xs).error = none) :
    let as := (writeLive c xs).actions
    ignored as = xs.takeWhile (fun p => p.1.access.known) ∧
    committed as = xs.dropWhile (fun p => p.1.access.known) ∧
    ignored as ++ committed as = xs := by
  cases xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons p ps =>
    obtain ⟨a, x, d⟩ := (liveFacts c p ps sizes).complete done
    refine ⟨a, d.trans x, ?_⟩
    have final := d.trans x
    simp only [report] at a final
    rw [a, final]
    exact List.takeWhile_append_dropWhile

theorem liveHead (c : Live) (p : Pair) (ps : List Pair) (sizes : sized (p :: ps)) :
    let r := writeLive c (p :: ps)
    let k := (ps.getLast?.getD p).1.key
    published r.actions = [k] ↔ r.error = none ∧ canAdvance c.choice k := by
  have h := (liveFacts c p ps sizes).heads
  simp only [report] at h
  dsimp only
  rw [h]
  split <;> simp [snapshotOnly, *]

theorem localIndex (c : Live) (xs : List Pair) (sizes : sized xs) :
    let r := writeLive c xs
    origin 0 xs r.index r.error := by
  cases xs with
  | nil => exact .inl rfl
  | cons p ps => exact (liveFacts c p ps sizes).index

theorem earlyValidation (c : Calls) (xs : List Pair) (e : Fault)
    (bad : validate none 0 xs = some e) :
    guarded (run c xs) = ⟨0, some e, [.enter, .leave]⟩ := by
  rw [run, bad]
  rfl

theorem interruption (r next : Result) (stop : r.error = some .interrupted) :
    handle r next = ⟨0, none, r.actions⟩ := by
  rw [handle, stop]
  rfl

theorem otherError (r next : Result) (e : Fault) (bad : r.error = some e)
    (different : e ≠ .interrupted) : handle r next = r := by
  simp [handle, bad, different]

theorem ancientStops (c : Calls) (xs : List Pair) (valid : validate none 0 xs = none)
    (e : Fault) (bad : (writeAncient c.ancient (ancientPart c.limit xs)).error = some e) :
    let a := writeAncient c.ancient (ancientPart c.limit xs)
    run c xs = if e = .interrupted then ok a.actions else a := by
  simp [run, valid, handle, bad]

theorem liveFollows (c : Calls) (xs : List Pair) (valid : validate none 0 xs = none)
    (ready : (writeAncient c.ancient (ancientPart c.limit xs)).error = none) :
    let a := writeAncient c.ancient (ancientPart c.limit xs)
    let l := writeLive c.live (livePart c.limit xs)
    run c xs = before a.actions (handle l (ok [])) := by
  simp [run, valid, handle, ready]

theorem bothDone (c : Calls) (xs : List Pair) (valid : validate none 0 xs = none)
    (ready : (writeAncient c.ancient (ancientPart c.limit xs)).error = none)
    (done : (writeLive c.live (livePart c.limit xs)).error = none) :
    let a := writeAncient c.ancient (ancientPart c.limit xs)
    let l := writeLive c.live (livePart c.limit xs)
    guarded (run c xs) = ⟨0, none, .enter :: (a.actions ++ l.actions ++ [.leave])⟩ := by
  simp [liveFollows c xs valid ready, handle, done, before, ok, guarded]

theorem resultOrigin (c : Calls) (xs : List Pair) (sizes : sized (livePart c.limit xs)) :
    origin 0 (livePart c.limit xs) (run c xs).index (run c xs).error := by
  cases valid : validate none 0 xs with
  | some e =>
    rw [run, valid]
    exact .inl rfl
  | none =>
    cases ready : (writeAncient c.ancient (ancientPart c.limit xs)).error with
    | some e =>
      rw [ancientStops c xs valid e ready]
      split
      · exact .inl rfl
      · exact .inl (ancientIndex _ _)
    | none =>
      rw [liveFollows c xs valid ready]
      have fromLive := localIndex c.live _ sizes
      unfold handle
      split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · exact fromLive

-- The Go error index is relative to the live slice. The corresponding
-- original pair also accounts for the earlier ancient prefix.
theorem nonzeroIndex (c : Calls) (xs : List Pair) (sizes : sized (livePart c.limit xs))
    (valid : validate none 0 xs = none) (linear : noWrap xs) (nz : (run c xs).index ≠ 0) :
    let r := run c xs
    ∃ p, (livePart c.limit xs)[r.index]? = some p ∧
      xs[(ancientPart c.limit xs).length + r.index]? = some p ∧
      p.1.access.header = false ∧ r.error = some (.missing p.1.key) := by
  obtain ⟨prior, p, rest, eq, index, absent, err⟩ := (resultOrigin c xs sizes).resolve_left nz
  have pair : (livePart c.limit xs)[(run c xs).index]? = some p := by
    rw [eq, index, Nat.zero_add, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  refine ⟨p, pair, ?_, absent, err⟩
  have absolute : (ancientPart c.limit xs ++ livePart c.limit xs)[(ancientPart c.limit xs).length +
      (run c xs).index]? = some p := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact pair
  rwa [cutover xs c.limit valid linear] at absolute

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

end Ghost.ReceiptImport
