import FrozenRead

namespace Ghost.FrozenRange

theorem plan_front (budget index used : Nat) (xs : List Chunk) :
    ∃ rest, xs = diskPlan width budget index used xs ++ rest := by
  rw [same_cut]
  induction xs generalizing index used with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    rw [decodedPlan]
    split
    · exact ⟨x :: xs, rfl⟩
    · obtain ⟨rest, eq⟩ := ih (index+1) (used+width x)
      exact ⟨rest, by rw [List.cons_append, ← eq]⟩

theorem retained_valid (files : Files) (budget : Nat) (xs : List Chunk) (h : valid files xs) :
    valid files (diskPlan width budget 0 0 xs) := by
  obtain ⟨rest, eq⟩ := plan_front budget 0 0 xs
  apply valid_front _ _ rest
  rwa [← eq]

theorem map_cut (size : Bytes → Nat) (budget index used : Nat) (xs : List Chunk) :
    decodedPlan size budget index used (xs.map Chunk.bytes) =
      (decodedPlan (fun x => size x.bytes) budget index used xs).map Chunk.bytes := by
  induction xs generalizing index used with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, decodedPlan, decodedPlan]
    split <;> simp [ih]

/-- The declared size is the stored length for raw rows and the observed
DecodedLen result for compressed rows. A rejected row is never decoded. -/
def archive (read : Chunk → Result Bytes) (declared : Bytes → Nat)
    (decode : Bytes → Result Bytes) (budget : Nat) (xs : List Chunk) : Result (List Bytes) :=
  match readSpans read (xs.length+1) (diskPlan width budget 0 0 xs) with
  | .failed e => .failed e
  | .ok chunks => checked decode (decodedPlan declared budget 0 0 chunks)

def success (files : Files) : Chunk → Result Bytes :=
  fetch files (fun _ => true) (fun _ => none)

theorem archive_order (files : Files) (declared : Bytes → Nat)
    (decode : Bytes → Result Bytes) (budget : Nat) (xs : List Chunk) (validRows : valid files xs) :
    archive (success files) declared decode budget xs =
      checked decode ((fitting width (fun c => declared c.bytes) budget 0 0 0 xs).map Chunk.bytes) := by
  unfold archive success
  rw [complete_read _ _ _ (retained_valid files budget xs validRows)]
  simp only [map_cut, both_limits]

theorem physical_error_first (read : Chunk → Result Bytes) (declared : Bytes → Nat)
    (decode : Bytes → Result Bytes) (budget : Nat) (xs : List Chunk)
    (before after : List Chunk) (x : Chunk) (fault : Failure)
    (split : spans (xs.length+1) (diskPlan width budget 0 0 xs) = before ++ x :: after)
    (ok : ∀ a ∈ before, ∃ b, read a = .ok b) (stop : read x = .failed fault) :
    archive read declared decode budget xs = .failed fault := by
  rw [archive, first_read_error _ _ _ _ _ _ _ split ok stop]

theorem decode_error_first (files : Files) (declared : Bytes → Nat)
    (decode : Bytes → Result Bytes) (budget : Nat) (xs : List Chunk) (validRows : valid files xs)
    (before after : List Bytes) (x : Bytes) (fault : Failure)
    (split : (fitting width (fun c => declared c.bytes) budget 0 0 0 xs).map Chunk.bytes =
      before ++ x :: after)
    (ok : ∀ a ∈ before, ∃ b, decode a = .ok b) (stop : decode x = .failed fault) :
    archive (success files) declared decode budget xs = .failed fault := by
  rw [archive_order _ _ _ _ _ validRows, split, first_failure _ _ _ _ _ ok stop]

theorem all_fitting (disk plain : Chunk → Nat) (budget index a b : Nat) (xs : List Chunk)
    (space : a + total disk xs ≤ budget) (room : b + total plain xs ≤ budget) :
    fitting disk plain budget index a b xs = xs := by
  induction xs generalizing index a b with
  | nil => rfl
  | cons x xs ih =>
    rw [fitting]
    simp only [total, List.map_cons, List.sum_cons] at space room
    split
    · omega
    · rw [ih _ _ _ (by unfold total; omega) (by unfold total; omega)]

theorem archive_success (files : Files) (declared : Bytes → Nat)
    (decode : Bytes → Result Bytes) (value : Bytes → Bytes) (budget : Nat) (xs : List Chunk)
    (validRows : valid files xs) (ok : ∀ x ∈ xs, decode x.bytes = .ok (value x.bytes))
    (space : budget = 0 ∨
      total width xs ≤ budget ∧ total (fun x => declared x.bytes) xs ≤ budget) :
    archive (success files) declared decode budget xs = .ok ((xs.map Chunk.bytes).map value) := by
  rw [archive_order _ _ _ _ _ validRows]
  have whole : fitting width (fun x => declared x.bytes) budget 0 0 0 xs = xs := by
    rcases space with all | bound
    · subst budget
      rw [← both_limits, no_limit]
    · apply all_fitting <;> simp [bound.1, bound.2]
  rw [whole]
  apply all_checked
  intro b hb
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hb
  exact ok _ hr

def request (status : Gate) (load : Nat → Result (List Chunk)) (read : Chunk → Result Bytes)
    (declared : Bytes → Nat) (decode : Bytes → Result Bytes) (budget : Nat) :
    Result (List Bytes) :=
  match status with
  | .unknownTable => .failed .table
  | .closed => .failed .closed
  | .bounds => .failed .outside
  | .ready count =>
    match load count with
    | .failed e => .failed e
    | .ok rows => archive read declared decode budget rows

theorem index_error (load : Nat → Result (List Chunk)) (read : Chunk → Result Bytes)
    (declared : Bytes → Nat) (decode : Bytes → Result Bytes) (budget n code : Nat)
    (h : load n = .failed (.index code)) :
    request (.ready n) load read declared decode budget = .failed (.index code) := by
  simp [request, h]

/-- Entry values refer to the retained physical index after normalization. -/
theorem complete_request (files : Files) (load : Nat → Result (List Chunk))
    (declared : Bytes → Nat) (decode : Bytes → Result Bytes)
    (items start hidden count budget : Nat) (first : Entry) (rest : List Entry)
    (inside : hidden ≤ start ∧ start < items ∧ 0 < count)
    (size : rest.length = min count (items-start))
    (loaded : load rest.length = .ok (fromIndex files first rest))
    (validRows : wellIndexed files first rest) :
    request (gate true false false false items start hidden count) load
        (success files) declared decode budget =
      checked decode ((fitting width (fun x => declared x.bytes) budget 0 0 0
        (fromIndex files first rest)).map Chunk.bytes) := by
  have passed := (gate_exact items start hidden count rest.length).2
    ⟨inside.2.1, inside.1, inside.2.2, size⟩
  rw [passed]
  simp only [request, loaded]
  exact archive_order _ _ _ _ _ (indexed_valid _ _ _ validRows)

def headerSuffix (live : List Bytes) (count : Nat) : Result (List Bytes) → List Bytes
  | .failed _ => live
  | .ok frozen => if headerMismatch frozen.length count then live else live ++ frozen.reverse

theorem header_limit : headerBudget = 2 * 1024 * 1024 := by decide

theorem incomplete_headers (live frozen : List Bytes) (n : Nat) (e : Failure)
    (short : frozen.length ≠ n) :
    headerSuffix live n (.failed e) = live ∧ headerSuffix live n (.ok frozen) = live := by
  simp [headerSuffix, headerMismatch, short]

theorem returned_headers (files : Files) (declared : Bytes → Nat)
    (decode : Bytes → Result Bytes) (value : Bytes → Bytes) (live : List Bytes) (xs : List Chunk)
    (validRows : valid files xs) (ok : ∀ x ∈ xs, decode x.bytes = .ok (value x.bytes))
    (disk : total width xs ≤ headerBudget)
    (room : total (fun x => declared x.bytes) xs ≤ headerBudget) :
    headerSuffix live xs.length (archive (success files) declared decode headerBudget xs) =
      live ++ ((xs.map Chunk.bytes).map value).reverse := by
  rw [archive_success _ _ _ _ _ _ validRows ok (Or.inr ⟨disk, room⟩)]
  simp [headerSuffix, headerMismatch]

end Ghost.FrozenRange
