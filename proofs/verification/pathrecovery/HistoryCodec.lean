import HistoryLayout
import HistoryBytes

namespace Ghost.PathRecovery

theorem slotCount (xs : List Slot) (offset : Nat) :
    (slotIndexes offset xs).length = xs.length := by
  induction xs generalizing offset with
  | nil => rfl
  | cons x xs ih => simp [slotIndexes,ih]

theorem accountCount (xs : List Entry) (c : Cursor) :
    (encode c xs).accounts.length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp [encode,ih]

theorem slotsBack {low : Key} {xs : List Slot} (order : orderedKeys low xs)
    (num offset : Nat) (tail : List SlotIndex) (bs : Blob) :
    readSlots low num num offset xs.length (slotIndexes offset xs ++ tail)
      (slotBytes xs ++ bs) = some ⟨xs,tail,bs,offset + (slotBytes xs).length⟩ := by
  induction xs generalizing low num offset with
  | nil => simp [slotIndexes,slotBytes,readSlots]
  | cons x xs ih =>
    have smaller : ¬low ≥ x.key := Nat.not_le_of_lt order.1
    have suffix := ih order.2 (num+1) (offset+x.old.length)
    simp only [slotIndexes,List.cons_append,List.length_cons,readSlots]
    rw [show slotBytes (x :: xs) = x.old ++ slotBytes xs from List.flatMap_cons]
    simp [smaller,List.append_assoc,suffix,Nat.add_assoc]

theorem ownerSlots {e : Entry} (order : orderedKeys 0 e.slots) (c : Cursor)
    (tail : List SlotIndex) (bs : Blob) :
    readSlots 0 (accountIndex c e).first c.number c.storage (accountIndex c e).count
      (slotIndexes c.storage e.slots ++ tail) (slotBytes e.slots ++ bs) =
    some ⟨e.slots,tail,bs,c.storage + (slotBytes e.slots).length⟩ := by
  by_cases empty : e.slots = []
  · simp [accountIndex,empty,slotIndexes,slotBytes,readSlots]
  · simpa [accountIndex,empty] using slotsBack order c.number c.storage tail bs

theorem entriesBack {prev : Option Address} {xs : List Entry} (order : ordered prev xs) (c : Cursor) :
    let s := encode c xs
    readEntries prev c s.accounts s.storage s.accountData s.slotData = some xs := by
  induction xs generalizing c prev with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨greater,slots,rest⟩ := order
    have ok : prev.any (fun x => x ≥ e.address) = false := by
      cases prev with
      | none => rfl
      | some x => simp [Nat.not_le_of_lt (greater x rfl)]
    simp only [encode,readEntries,ownerSlots slots c]
    have next := ih rest (advance c e)
    simp only [advance] at next
    simp [accountIndex,ok]
    exact next

def proper (xs : List Entry) :=
  ∀ e ∈ xs, bound 20 e.address ∧ bound 1 e.old.length ∧
    ∀ s ∈ e.slots, bound 32 s.key ∧ bound 1 s.old.length

def within (c : Cursor) (s : Streams) :=
  bound 4 (c.account + s.accountData.length) ∧
  bound 4 ((c.number + s.storage.length) * slotWidth) ∧
  bound 4 (c.storage + s.slotData.length)

structure Admissible (h : History) : Prop where
  header : h.header.fits
  nonempty : h.entries ≠ []
  order : ordered none h.entries
  values : proper h.entries
  size : within {} (encode {} h.entries)
  indexBytes : h.entries.length * accountWidth < 2^63

theorem slotFits {xs : List Slot} {offset : Nat}
    (data : ∀ s ∈ xs, bound 32 s.key ∧ bound 1 s.old.length)
    (small : bound 4 (offset + (slotBytes xs).length)) :
    ∀ i ∈ slotIndexes offset xs, i.fits := by
  induction xs generalizing offset with
  | nil => simp [slotIndexes]
  | cons x xs ih =>
    rw [show slotBytes (x :: xs) = x.old ++ slotBytes xs from List.flatMap_cons,
        List.length_append,← Nat.add_assoc] at small
    intro i present
    simp only [slotIndexes,List.mem_cons] at present
    rcases present with rfl | rest
    · exact ⟨(data x List.mem_cons_self).1,(data x List.mem_cons_self).2,
        Nat.lt_of_le_of_lt (by simp; omega) small⟩
    · exact ih (fun s mem => data s (List.mem_cons_of_mem _ mem)) small i rest

theorem rowFits {c : Cursor} {xs : List Entry} (p : proper xs) (s : within c (encode c xs)) :
    (encode c xs).fits := by
  induction xs generalizing c with
  | nil => simp [Streams.fits,encode]
  | cons e xs ih =>
    have entry := p e List.mem_cons_self
    simp only [within,encode,List.length_append,slotCount,← Nat.add_assoc] at s
    have tail := ih (fun a mem => p a (List.mem_cons_of_mem _ mem)) (c := advance c e) s
    obtain ⟨a,b,d⟩ := s
    unfold bound at a b d
    unfold slotWidth at b
    constructor
    · intro k present
      simp only [encode,List.mem_cons] at present
      rcases present with rfl | rest
      · refine ⟨entry.1,entry.2.1,?_,?_,?_⟩ <;> simp only [accountIndex,bound] <;> try omega
        split <;> omega
      · exact tail.1 _ rest
    · intro k present
      simp only [encode,List.mem_append] at present
      rcases present with head | rest
      · exact slotFits entry.2.2 (offset := c.storage) (by unfold bound; omega) k head
      · exact tail.2 _ rest

theorem historyBack {h : History} (ok : Admissible h) :
    readHistory (writeHistory h) = some h := by
  have nonempty : (encode {} h.entries).accounts ≠ [] :=
    List.ne_nil_of_length_pos (by rw [accountCount]; exact List.length_pos_iff.mpr ok.nonempty)
  simp only [readHistory,writeHistory,archiveBack ok.header (rowFits ok.values ok.size) nonempty,
    entriesBack ok.order,Option.map_some]

theorem freezerIndex (n : Nat) : position (n + 1) = n := rfl

end Ghost.PathRecovery

#print axioms Ghost.PathRecovery.slotCount
#print axioms Ghost.PathRecovery.accountCount
#print axioms Ghost.PathRecovery.slotsBack
#print axioms Ghost.PathRecovery.ownerSlots
#print axioms Ghost.PathRecovery.entriesBack
#print axioms Ghost.PathRecovery.slotFits
#print axioms Ghost.PathRecovery.rowFits
#print axioms Ghost.PathRecovery.historyBack
#print axioms Ghost.PathRecovery.freezerIndex
