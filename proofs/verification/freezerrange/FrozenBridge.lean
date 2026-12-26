import FrozenTrials
import FrozenTrace

namespace Ghost.FrozenRange

/-- Physical table premise. Deleting complete files can leave a virtual
tail in the first retained file. The index contains one extra endpoint. -/
structure Present (f : Fixture) (q : Probe) : Prop where
  retained : f.offset ≤ f.hidden
  shown : f.hidden ≤ q.start
  written : q.start < f.items
  positive : 0 < q.count
  entries : f.entries.length = f.items - f.offset + 1
  within : f.items ≤ max64

def records (f : Fixture) (q : Probe) : Nat :=
  clipped f.items q.start q.count

def window (f : Fixture) (q : Probe) : List Entry :=
  let relative := q.start - f.offset
  normalize relative ((f.entries.drop relative).take (records f q + 1))

theorem accepted (f : Fixture) (q : Probe) (h : Present f q) :
    gate true false false false f.items q.start f.hidden q.count = .ready (records f q) := by
  rw [gate_exact]
  exact ⟨h.written, h.shown, h.positive, clipped_min _ _ _⟩

theorem window_length (f : Fixture) (q : Probe) (h : Present f q) :
    (window f q).length = records f q + 1 := by
  have norm (xs : List Entry) : (normalize (q.start-f.offset) xs).length = xs.length := by
    match xs with
    | [] | [_] | _ :: _ :: _ => rfl
  have limit := positive_in_bounds (accepted f q h) h.within
  have le := Nat.le_trans h.retained h.shown
  unfold window
  rw [norm, List.length_take, List.length_drop, h.entries]
  omega

theorem machine_index (f : Fixture) (q : Probe) (h : Present f q)
    (diskLimit : f.entries.length * indexBytes ≤ 9223372036854775807) :
    (q.start - f.offset) * indexBytes + (records f q + 1) * indexBytes ≤
      9223372036854775807 ∧ records f q + 1 ≤ 9223372036854775807 := by
  have ready := accepted f q h
  have limit := positive_in_bounds ready h.within
  have bound := (index_bounds ready h.retained limit.1).2.2
  rw [h.entries] at diskLimit
  unfold indexBytes at diskLimit bound ⊢
  omega

theorem loaded_window (f : Fixture) (q : Probe) (h : Present f q) :
    ∃ first rest, window f q = first :: rest ∧
      rest.length = records f q ∧
      f.load q (records f q) = .ok (fromIndex f.content first rest) := by
  have len := window_length f q h
  cases w : window f q with
  | nil => simp [w] at len
  | cons first rest =>
    rw [w, List.length_cons] at len
    have n := Nat.succ.inj len
    refine ⟨first, rest, rfl, n, ?_⟩
    unfold window at w
    simp only [Fixture.load, w, n, if_true]

theorem physical_exact (files : Files) (load : Nat → Result (List Chunk))
    (n budget : Nat) (xs : List Chunk) (h : valid files xs) (ready : load n = .ok xs) :
    let chosen := diskPlan width budget 0 0 xs
    physicalResult (.ready n) load (success files) budget =
      .ok (chosen.map width, payload chosen) := by
  have ok : ∀ c ∈ spans (xs.length+1) (diskPlan width budget 0 0 xs),
      success files c = .ok c.bytes := by
    intro c hc
    have good := spans_readable files _ _ (retained_valid files budget xs h) c hc
    unfold readable at good
    simp [success, fetch, good]
  simp only [physicalResult, ready, all_checked _ Chunk.bytes _ ok]
  exact congrArg (fun bs => Result.ok ((diskPlan width budget 0 0 xs).map width, bs))
    (span_bytes _ _)

/-- A successful physical read identifies the exact input bytes for the
second pass. Codec errors can still stop that pass without a partial answer. -/
theorem indexed_request (f : Fixture) (q : Probe) (h : Present f q)
    (normal : q.mode = .normal)
    (consistent : ∀ first rest, window f q = first :: rest → wellIndexed f.content first rest) :
    ∃ first rest,
      let xs := fromIndex f.content first rest
      let selected := diskPlan width q.budget 0 0 xs
      let returned := fitting width (fun c => f.declared c.bytes) q.budget 0 0 0 xs
      window f q = first :: rest ∧ xs.length = records f q ∧
      (observe f q).physical = .ok (selected.map width, payload selected) ∧
      (observe f q).output = checked f.convert (returned.map Chunk.bytes) := by
  obtain ⟨a, entries, split, len, load⟩ := loaded_window f q h
  have validRows := indexed_valid f.content a entries (consistent a entries split)
  refine ⟨a, entries, split, (index_length _ _ _).trans len, ?_, ?_⟩
  · simp only [observe, normal, Mode.unavailable, accepted f q h]
    exact physical_exact _ _ _ _ _ validRows load
  · simp only [observe, normal, Mode.unavailable, accepted f q h, request, load]
    exact archive_order _ _ _ _ _ validRows

/-- Consecutive entries of a single file require just the final read. -/
theorem one_run (index : Nat) (p : Chunk) (xs : List Chunk)
    (same : ∀ x ∈ xs, x.file = p.file) :
    gather (index + xs.length + 1) (index + xs.length) index p xs =
      [⟨p.file, p.start, p.bytes ++ payload xs⟩] := by
  induction xs generalizing index p with
  | nil => simp [gather, emit, skipSpan, payload]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at same
    have join : extendSpan index (index+(x::xs).length) x.file p.file = true := by
      simp [extendSpan, same.1]
    have step : index+(x::xs).length = index+1+xs.length := by
      rw [List.length_cons]
      omega
    rw [gather, if_pos join, step, ih (index+1) (joined p x) same.2]
    simp [joined, payload]

theorem one_archived_item (files : Files) (c : Chunk) (live : List Bytes)
    (declared : Bytes → Nat) (decode : Bytes → Result Bytes) (value : Bytes)
    (ok : decode c.bytes = .ok value) (h : readable files c) :
    headerSuffix live 1 (archive (success files) declared decode headerBudget [c]) =
      live ++ [value] := by
  have validRows : valid files [c] := by simp [valid, h, ordered, linked]
  rw [archive_order _ _ _ _ _ validRows]
  simp [fitting, checked, ok, headerSuffix, headerMismatch]

end Ghost.FrozenRange
