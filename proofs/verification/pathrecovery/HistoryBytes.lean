import HistoryWire

namespace Ghost.PathRecovery

theorem beSize (n x : Nat) : (be n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [be,ih]

theorem beRead {n x : Nat} (h : bound n x) : number (be n x) = x := by
  unfold bound at h
  induction n generalizing x with
  | zero =>
    simp at h
    exact h.symm
  | succ n ih =>
    rw [Nat.pow_succ] at h
    simp only [be,number,List.foldl_append,List.foldl_cons,List.foldl_nil,UInt8.toNat_ofNat']
    change number (be n (x / 256)) * 256 + x % 256 = x
    rw [ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).2 h)]
    omega

theorem leading (n x : Nat) (bs : Blob) :
    (be n x ++ bs).take n = be n x := List.take_left' (beSize _ _)

theorem remainder (n x : Nat) (bs : Blob) :
    (be n x ++ bs).drop n = bs := List.drop_left' (beSize _ _)

theorem accountSize (a : AccountIndex) : (putAccount a).length = accountWidth := by
  simp only [putAccount,List.length_append,beSize]
  rfl

theorem slotSize (s : SlotIndex) : (putSlot s).length = slotWidth := by
  simp only [putSlot,List.length_append,beSize]
  rfl

theorem accountBack {a : AccountIndex} (h : a.fits) : getAccount (putAccount a) = a := by
  obtain ⟨ha,hs,ho,hf,hc⟩ := h
  simp only [getAccount,putAccount,List.append_assoc,leading,remainder,addressWidth,
    beRead ha,beRead hs,beRead ho,beRead hf,beRead hc]

theorem slotBack {s : SlotIndex} (h : s.fits) : getSlot (putSlot s) = s := by
  obtain ⟨hk,hs,ho⟩ := h
  simp only [getSlot,putSlot,List.append_assoc,leading,remainder,keyWidth,beRead hk,beRead hs,beRead ho]

variable {α : Type} {n : Nat} {put : α → Blob} {read : Blob → α}

theorem joinedSize (size : ∀ x, (put x).length = n) (xs : List α) :
    (xs.flatMap put).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [size,ih,Nat.succ_mul,Nat.add_comm]

theorem pieces (size : ∀ x, (put x).length = n) (xs : List α)
    (valid : ∀ x ∈ xs, read (put x) = x) :
    chunks n read xs.length (xs.flatMap put) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.flatMap_cons,chunks,List.take_left' (size x),
      List.drop_left' (size x),valid x List.mem_cons_self,ih (fun y h => valid y (List.mem_cons_of_mem x h))]

theorem unpack {xs : List α} (positive : 0 < n) (size : ∀ x, (put x).length = n)
    (valid : ∀ x ∈ xs, read (put x) = x) :
    chunks n read ((xs.flatMap put).length / n) (xs.flatMap put) = xs := by
  rw [joinedSize size,Nat.mul_div_cancel _ positive]
  exact pieces size xs valid

theorem metadataSize (m : Meta) :
    (putMeta m).length = headerWidth + m.incomplete.length * addressWidth := by
  simp only [putMeta,List.length_cons,List.length_append,beSize,joinedSize (beSize addressWidth)]
  unfold headerWidth keyWidth addressWidth
  omega

theorem metadataBack {m : Meta} (h : m.fits) : getMeta (putMeta m) = some m := by
  obtain ⟨p,r,b,flags⟩ := h
  have ok : chunks addressWidth number
      ((m.incomplete.flatMap (be addressWidth)).length / addressWidth)
      (m.incomplete.flatMap (be addressWidth)) = m.incomplete :=
    unpack (by decide) (beSize addressWidth) (fun x mem => beRead (flags x mem))
  have total := metadataSize m
  unfold putMeta at total
  simp only [List.length_cons] at total
  simp only [putMeta,getMeta,total,Nat.add_sub_cancel_left,Nat.mul_mod_left,ne_eq,not_true_eq_false,
    Nat.not_lt_of_ge (Nat.le_add_right _ _),or_self,↓reduceIte]
  simp only [List.append_assoc,leading,remainder,ok,keyWidth,beRead p,beRead r,beRead b]

theorem archiveBack {m : Meta} {s : Streams} (metaOK : m.fits) (fits : s.fits)
    (nonempty : s.accounts ≠ []) : unarchive (archive m s) = some (m,s) := by
  have account := unpack (by decide : 0 < accountWidth) accountSize
    (fun x mem => accountBack (fits.1 x mem))
  have storage := unpack (by decide : 0 < slotWidth) slotSize
    (fun x mem => slotBack (fits.2 x mem))
  have notEmpty : (s.accounts.flatMap putAccount).isEmpty = false := by
    have len := joinedSize accountSize s.accounts
    have pos := List.length_pos_iff.mpr nonempty
    unfold accountWidth at len
    exact List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos (by omega))
  have alignment : (s.accounts.flatMap putAccount).length % accountWidth = 0 ∧
      (s.storage.flatMap putSlot).length % slotWidth = 0 := by
    simp [joinedSize accountSize,joinedSize slotSize]
  simp only [archive,unarchive,metadataBack metaOK,notEmpty,alignment,account,storage]
  simp

end Ghost.PathRecovery

#print axioms Ghost.PathRecovery.beSize
#print axioms Ghost.PathRecovery.beRead
#print axioms Ghost.PathRecovery.leading
#print axioms Ghost.PathRecovery.remainder
#print axioms Ghost.PathRecovery.accountSize
#print axioms Ghost.PathRecovery.slotSize
#print axioms Ghost.PathRecovery.accountBack
#print axioms Ghost.PathRecovery.slotBack
#print axioms Ghost.PathRecovery.joinedSize
#print axioms Ghost.PathRecovery.pieces
#print axioms Ghost.PathRecovery.unpack
#print axioms Ghost.PathRecovery.metadataSize
#print axioms Ghost.PathRecovery.metadataBack
#print axioms Ghost.PathRecovery.archiveBack
