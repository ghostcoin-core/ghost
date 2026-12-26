import ByteRules
import SlotFlush

namespace Ghost.StateFinal

theorem trimPart (bs : Bytes) : ∃ n, List.replicate n 0 ++ trim bs = bs := by
  induction bs with
  | nil => exact ⟨0,rfl⟩
  | cons x xs ih =>
    obtain ⟨n,part⟩ := ih
    by_cases same : x = 0
    · exact ⟨n+1,by simp [List.replicate_succ,trim,same,part]⟩
    · exact ⟨0,by simp [trim,same]⟩

theorem trimmed (bs : Bytes) (len : bs.length = width) :
    (trim bs).length ≤ width ∧ pad (trim bs) = bs := by
  obtain ⟨n,part⟩ := trimPart bs
  have total := congrArg List.length part
  simp [len] at total
  exact ⟨by omega,by unfold pad; rw [show width - (trim bs).length = n by omega,part]⟩

theorem nonzero (bs : Bytes) (len : bs.length = width) (nz : bs ≠ zeroWord) : trim bs ≠ [] := by
  intro empty
  have back := (trimmed bs len).2
  rw [empty] at back
  exact nz (by simpa [pad,zeroWord] using back.symm)

theorem lowSingle (bs : Bytes) (small : singleLow bs) :
    ∃ b : UInt8, bs = [b] ∧ b.toNat < 128 := by
  unfold singleLow at small
  split at small
  · exact ⟨_,rfl,by omega⟩
  · contradiction

theorem shortHeader (n : Nat) (len : n ≤ width) :
    (UInt8.ofNat (128+n)).toNat = 128 + n ∧ 128 + n < 184 := by
  unfold width at len
  simp only [UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl,by omega⟩

theorem splitEncoded (bs : Bytes) (len : bs.length ≤ width) :
    splitShort (encodeShort bs) = some bs := by
  unfold encodeShort
  split
  next low =>
    obtain ⟨b,rfl,small⟩ := lowSingle bs low
    simp [splitShort,small]
  next notLow =>
    obtain ⟨tag,size⟩ := shortHeader bs.length len
    simp only [splitShort,tag]
    rw [if_neg (by omega),if_pos ⟨size,by omega,notLow⟩]

theorem wordRoundtrip (bs : Bytes) (len : bs.length = width) :
    decodeWord (encodeWord bs) = some bs := by
  unfold encodeWord
  split
  next zero => rw [zero]; rfl
  next =>
    have part := trimmed bs len
    simp [decodeWord,splitEncoded (trim bs) part.1,part.2]

theorem actionEncoding (word : Word → Bytes) (zero : ∀ v, word v = zeroWord ↔ v = 0)
    (old next : Word) : updateBytes word old (effect old next) = encodeWord (word next) := by
  by_cases same : next = old
  · simp [same,effect,updateBytes]
  · by_cases z : next = 0
    · subst next
      simp [effect,same,updateBytes,encodeWord,zero]
    · simp [effect,same,z,updateBytes,encodeWord,zero]

theorem flushBytes {c : Bool} {s : Slot} (h : Good c s)
    (word : Word → Bytes) (len : ∀ v, (word v).length = width)
    (zero : ∀ v, word v = zeroWord ↔ v = 0) :
    decodeWord (updateBytes word s.trie (nodeUpdate s).2) = some (word (latest s)) := by
  rw [(flush h).action,actionEncoding word zero]
  exact wordRoundtrip _ (len _)

end Ghost.StateFinal

#print axioms Ghost.StateFinal.trimPart
#print axioms Ghost.StateFinal.trimmed
#print axioms Ghost.StateFinal.nonzero
#print axioms Ghost.StateFinal.lowSingle
#print axioms Ghost.StateFinal.shortHeader
#print axioms Ghost.StateFinal.splitEncoded
#print axioms Ghost.StateFinal.wordRoundtrip
#print axioms Ghost.StateFinal.actionEncoding
#print axioms Ghost.StateFinal.flushBytes
