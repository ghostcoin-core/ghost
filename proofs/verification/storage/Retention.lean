import StorageLayout

namespace Ghost.Storage

def negateWord (n : Nat) := (2^64 - n) % 2^64

def priority (height : Nat) : Int :=
  let w := negateWord height
  if w < 2^63 then (w : Int) else (w : Int) - 2^64

-- The queue stores -int64(height) and the writer reads uint64(-priority).
theorem readPriority (height : Nat) (fits : height < 2^64) :
    negateWord (negateWord height) = height := by
  unfold negateWord
  omega

theorem signedPriority (height : Nat) (fits : height < 2^63) :
    priority height = -(height : Int) := by
  dsimp [priority, negateWord]
  split <;> omega

theorem oldestFirst (a b : Nat) (ha : a < 2^63) (hb : b < 2^63) :
    priority a > priority b ↔ a < b := by
  rw [signedPriority a ha, signedPriority b hb]
  omega

def released (trace : List Maintenance) := trace.filterMap fun e =>
  match e with
  | .release r => some r
  | _ => none

def restored (trace : List Maintenance) := trace.filterMap fun e =>
  match e with
  | .restore r => some r
  | _ => none

def expired (cut : Nat) (r : Ref) := decide (r.height ≤ cut)

def kept (cut : Nat) (queue : List Ref) := queue.dropWhile (expired cut)

theorem releasePrefix (cut : Nat) (queue : List Ref) :
    released (drain cut queue) = queue.takeWhile (expired cut) := by
  induction queue with
  | nil => rfl
  | cons r rs ih =>
    by_cases old : r.height ≤ cut
    · simp [drain, Nat.not_lt.mpr old, released, expired, old] at ih ⊢
      exact ih
    · simp [drain, Nat.lt_of_not_ge old, released, expired, old]

theorem restoreFirst (cut : Nat) (queue : List Ref) :
    restored (drain cut queue) = (kept cut queue).take 1 := by
  induction queue with
  | nil => rfl
  | cons r rs ih =>
    by_cases old : r.height ≤ cut
    · simp [drain, Nat.not_lt.mpr old, restored, kept, expired, old] at ih ⊢
      exact ih
    · simp [drain, Nat.lt_of_not_ge old, restored, kept, expired, old]

theorem partitionQueue (cut : Nat) (queue : List Ref) :
    released (drain cut queue) ++ kept cut queue = queue := by
  rw [releasePrefix]
  exact List.takeWhile_append_dropWhile

theorem neverReleaseRecent (cut : Nat) (queue : List Ref) :
    ∀ r ∈ released (drain cut queue), r.height ≤ cut := by
  rw [releasePrefix]
  induction queue with
  | nil => simp
  | cons r rs ih =>
    rw [List.takeWhile_cons]
    split
    · rename_i h
      simp [expired] at h
      simpa [h] using ih
    · simp

theorem keepOnlyRecent (cut : Nat) (queue : List Ref)
    (sorted : queue.Pairwise (fun a b => a.height ≤ b.height)) :
    ∀ r ∈ kept cut queue, cut < r.height := by
  induction queue with
  | nil => simp [kept]
  | cons r rs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    rw [kept, List.dropWhile_cons]
    split
    · exact ih tail
    · rename_i h
      simp [expired] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · exact h
      · exact Nat.lt_of_lt_of_le h (head _ mem)

theorem firstWindow (x : Input) (young : x.block.height ≤ 128) :
    maintain x = [.reference x.root, .push ⟨x.root, x.block.height⟩] := by
  simp [maintain, window, young]

theorem matureOrder (x : Input) (old : 128 < x.block.height) :
    let cut := x.block.height - 128
    maintain x = .reference x.root :: .push ⟨x.root, x.block.height⟩ :: .measure ::
      (cap x.cache ++ flush x.cache cut ++ drain cut x.cache.queue) := by
  simp [maintain, window, Nat.not_le.mpr old]

theorem capIff (c : Cache) :
    cap c ≠ [] ↔ c.nodes > c.dirtyMiB * 1048576 ∨ c.images > 4194304 := by
  simp [cap, imageLimit, Nat.mul_assoc]
  omega

theorem capTarget (c : Cache) (pressure : cap c ≠ []) :
    cap c = [.cap (Int.ofNat (c.dirtyMiB * 1048576) - 102400) c.capError] := by
  simp [cap, idealBatch, imageLimit, Nat.mul_assoc, (capIff c).mp pressure]

theorem noEarlyFlush (c : Cache) (cut : Nat) (early : c.elapsed ≤ c.interval) :
    flush c cut = [] := by
  simp [flush, Int.not_lt.mpr early]

theorem postponed (c : Cache) (cut : Nat) (due : c.interval < c.elapsed)
    (missing : c.chosenRoot = none) : flush c cut = [.lookup cut] := by
  simp [flush, due, missing]

-- The cached writer does not branch on the mature flush return value.
theorem matureFlush (c : Cache) (cut root : Nat) (due : c.interval < c.elapsed)
    (found : c.chosenRoot = some root) :
    flush c cut = [.lookup cut, .flush root c.flushError, .reset cut] := by
  simp [flush, due, found]

#print axioms readPriority
#print axioms signedPriority
#print axioms oldestFirst
#print axioms releasePrefix
#print axioms restoreFirst
#print axioms partitionQueue
#print axioms neverReleaseRecent
#print axioms keepOnlyRecent
#print axioms firstWindow
#print axioms matureOrder
#print axioms capIff
#print axioms capTarget
#print axioms noEarlyFlush
#print axioms postponed
#print axioms matureFlush

end Ghost.Storage
