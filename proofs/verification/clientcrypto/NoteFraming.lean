import Std
import ClientCryptoLayout
import DomainSeparation

namespace Ghost.ClientCrypto

-- Structured plaintext fields of note version 2 and the first 128 bytes of note version 3.
structure NoteFields where
  typeTag : List Nat
  number : Nat
  amount : Nat
  contentFingerprint : List Nat
  contentLength : Nat
  rule : List Nat
  salt : List Nat
deriving DecidableEq, Repr

def NoteFields.Valid (f : NoteFields) : Prop :=
  (f.typeTag = coinV2Bytes ∨ f.typeTag = dataV2Bytes) ∧
  f.number < 2 ^ 64 ∧
  f.amount ≤ vMax ∧
  f.contentFingerprint.length = 32 ∧ ValidBytes f.contentFingerprint ∧
  f.contentLength < 2 ^ 64 ∧
  f.rule.length = 32 ∧ ValidBytes f.rule ∧
  f.salt.length = saltBytes ∧ ValidBytes f.salt

-- Structured capsule occupying bytes 128..352 of every version 3 note plaintext.
inductive CapsuleData
  | empty
  | policy (policyAddress policyCodehash overrideHash actionTag actionSalt params : List Nat)
deriving DecidableEq, Repr

def CapsuleData.Valid : CapsuleData → Prop
  | .empty => True
  | .policy addr code ov tag salt params =>
    addr.length = policyAddressBytes ∧ ValidBytes addr ∧
    code.length = 32 ∧ ValidBytes code ∧
    ov.length = 32 ∧ ValidBytes ov ∧
    tag.length = 32 ∧ ValidBytes tag ∧
    salt.length = 32 ∧ ValidBytes salt ∧
    params.length ≤ capsuleParamsBytes ∧ ValidBytes params

-- Exact 128-byte encoding matching `NoteContents::fields` (`client/src/note.rs`).
def writeV2Fields (version : Nat) (f : NoteFields) : List Nat :=
  [version, schemeId] ++
  f.typeTag ++
  encodeBE 8 f.number ++
  encodeBE 12 f.amount ++
  f.contentFingerprint ++
  encodeBE 8 f.contentLength ++
  f.rule ++
  f.salt ++
  List.replicate 16 0

-- Exact 128-byte decoder matching `NoteContents::read_fields` (`client/src/note.rs`).
def readV2Fields (expectedVersion : Nat) (bs : List Nat) : Option NoteFields :=
  if bs.length = noteV2PlaintextBytes ∧ ValidBytes bs then
    if bs.take 2 = [expectedVersion, schemeId] then
      let t := (bs.drop atType).take 2
      if t = coinV2Bytes ∨ t = dataV2Bytes then
        if bs.drop atPadding = List.replicate 16 0 then
          let amt := decodeBE ((bs.drop atAmount).take 12)
          if amt ≤ vMax then
            some {
              typeTag := t
              number := decodeBE ((bs.drop atNumber).take 8)
              amount := amt
              contentFingerprint := (bs.drop atContentFingerprint).take 32
              contentLength := decodeBE ((bs.drop atContentLength).take 8)
              rule := (bs.drop atRule).take 32
              salt := (bs.drop atSalt).take saltBytes
            }
          else none
        else none
      else none
    else none
  else none

-- Exact 224-byte capsule encoding matching `Capsule::to_bytes` (`client/src/note.rs`).
def writeCapsule : CapsuleData → List Nat
  | .empty => List.replicate capsuleBytes 0
  | .policy addr code ov tag salt params =>
    [capsuleVersion1] ++
    addr ++ code ++ ov ++ tag ++ salt ++
    [params.length] ++
    params ++
    List.replicate (capsuleParamsBytes - params.length) 0 ++
    List.replicate capsuleTailPad 0

-- Exact 224-byte capsule decoder matching `Capsule::from_bytes` (`client/src/note.rs`).
def readCapsule (bs : List Nat) : Option CapsuleData :=
  if bs.length = capsuleBytes ∧ ValidBytes bs then
    match bs with
    | v :: rest =>
      if v = capsuleVersionEmpty then
        if rest = List.replicate (capsuleBytes - 1) 0 then some .empty else none
      else if v = capsuleVersion1 then
        match rest.drop (policyAddressBytes + 32 + 32 + 32 + 32) with
        | plen :: tail =>
          if plen ≤ capsuleParamsBytes then
            if tail.drop plen = List.replicate (capsuleParamsBytes - plen + capsuleTailPad) 0 then
              some (.policy
                (rest.take policyAddressBytes)
                ((rest.drop policyAddressBytes).take 32)
                ((rest.drop (policyAddressBytes + 32)).take 32)
                ((rest.drop (policyAddressBytes + 64)).take 32)
                ((rest.drop (policyAddressBytes + 96)).take 32)
                (tail.take plen))
            else none
          else none
        | [] => none
      else none
    | [] => none
  else none

def writeV3Plaintext (f : NoteFields) (c : CapsuleData) : List Nat :=
  writeV2Fields noteVersion3 f ++ writeCapsule c

def noteAssociatedData (chainId : Nat) (leaf : List Nat) : List Nat :=
  encodeBE 8 chainId ++ leaf

def makeNonce (prefixBytes suffixBytes : List Nat) : List Nat :=
  prefixBytes ++ suffixBytes

def sealNote (nonce ciphertext polyTag : List Nat) : List Nat :=
  nonce ++ ciphertext ++ polyTag

def padRevealNote (noteV2 : List Nat) : List Nat :=
  noteV2 ++ List.replicate capsuleBytes 0

def unpadRevealNote (note : List Nat) : Option (List Nat) :=
  if note.length = noteBytes ∧ note.drop revealNoteBytes = List.replicate capsuleBytes 0 then
    some (note.take revealNoteBytes)
  else
    none

def saltedCommitPayload (fp salt note lookupTag : List Nat) : List Nat :=
  saltedCommitVersion ++ fp ++ salt ++ note ++ lookupTag

-- Bucket bit depth (`note_tag::bucket_bits` in `client/src/note_tag.rs`).
def bucketBits (noteCount : Nat) : Nat :=
  if noteCount / minBucketNotes = 0 then 0
  else min (Nat.log2 (noteCount / minBucketNotes)) maxBucketBits

-- Nonce random-suffix space and exact combinatorial birthday collision counts.
def nonceSuffixSpace : Nat := 2 ^ (8 * nonceRandomBytes)

def fallingFact (N : Nat) : Nat → Nat
  | 0 => 1
  | q + 1 => fallingFact N q * (N - q)

def pairCount (q : Nat) : Nat := q * (q - 1) / 2

def allTuples (N : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | q + 1 => (allTuples N q).flatMap (fun xs => (List.range N).map (fun x => xs ++ [x]))

theorem note_size_equations :
    noteV2PlaintextBytes = 128 ∧
    capsuleBytes = 224 ∧
    notePlaintextBytes = noteV2PlaintextBytes + capsuleBytes ∧
    notePlaintextBytes = 352 ∧
    noteNonceBytes = noncePrefixBytes + nonceRandomBytes ∧
    noteNonceBytes = 12 ∧
    noteTagBytes = 16 ∧
    noteBytes = noteNonceBytes + notePlaintextBytes + noteTagBytes ∧
    noteBytes = 380 ∧
    revealNoteBytes = noteNonceBytes + noteV2PlaintextBytes + noteTagBytes ∧
    revealNoteBytes = 156 ∧
    revealNoteBytes + capsuleBytes = noteBytes ∧
    saltedCommitDataBytes = 2 + 32 + saltBytes + noteBytes + indexLookupTagBytes ∧
    saltedCommitDataBytes = 446 := by
  decide

theorem writeV2Fields_length {ver : Nat} {f : NoteFields} (hf : f.Valid) :
    (writeV2Fields ver f).length = noteV2PlaintextBytes := by
  rcases hf with ⟨ht, _, _, hcf, _, _, hrule, _, hsalt, _⟩
  have htlen : f.typeTag.length = 2 := by
    rcases ht with h | h <;> simp [h, coinV2Bytes, dataV2Bytes]
  simp [writeV2Fields, htlen, hcf, hrule, hsalt, encodeBE_length, saltBytes, noteV2PlaintextBytes]

private theorem validBytes_append {a b : List Nat} (ha : ValidBytes a) (hb : ValidBytes b) :
    ValidBytes (a ++ b) := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

private theorem validBytes_replicate_zero (n : Nat) : ValidBytes (List.replicate n 0) := by
  intro x hx
  rw [List.mem_replicate] at hx
  rw [hx.2]
  decide

private theorem take_append_exact {α : Type} (xs ys : List α) :
    (xs ++ ys).take xs.length = xs := by
  simp

private theorem drop_append_exact {α : Type} (xs ys : List α) :
    (xs ++ ys).drop xs.length = ys := by
  simp

private theorem replicate_append (a b x : Nat) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, ih, Nat.succ_add, List.replicate_succ]

private theorem drop_append_ge {α : Type} (xs ys : List α) (k : Nat) (hk : xs.length ≤ k) :
    (xs ++ ys).drop k = ys.drop (k - xs.length) := by
  rw [List.drop_append]
  have h1 : xs.drop k = [] := List.drop_eq_nil_of_le hk
  simp [h1]

theorem readV2Fields_writeV2Fields {ver : Nat} (hver : ver < 256) {f : NoteFields} (hf : f.Valid) :
    readV2Fields ver (writeV2Fields ver f) = some f := by
  rcases hf with ⟨ht, hnum, hamt, hcfLen, hcfVal, hclen, hruleLen, hruleVal, hsaltLen, hsaltVal⟩
  have htlen : f.typeTag.length = 2 := by
    rcases ht with h | h <;> simp [h, coinV2Bytes, dataV2Bytes]
  have htval : ValidBytes f.typeTag := by
    rcases ht with h | h <;> (rw [h]; decide)
  have hlen : (writeV2Fields ver f).length = noteV2PlaintextBytes :=
    writeV2Fields_length ⟨ht, hnum, hamt, hcfLen, hcfVal, hclen, hruleLen, hruleVal, hsaltLen, hsaltVal⟩
  have hval : ValidBytes (writeV2Fields ver f) := by
    unfold writeV2Fields
    refine validBytes_append (validBytes_append (validBytes_append (validBytes_append
      (validBytes_append (validBytes_append (validBytes_append (validBytes_append ?_ htval)
      (encodeBE_valid 8 _)) (encodeBE_valid 12 _)) hcfVal) (encodeBE_valid 8 _)) hruleVal)
      hsaltVal) (validBytes_replicate_zero 16)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hver
    · decide
  -- Normalize `writeV2Fields` as a right-associated chain of fixed-length segments.
  let s0 := [ver, schemeId]
  let s1 := f.typeTag
  let s2 := encodeBE 8 f.number
  let s3 := encodeBE 12 f.amount
  let s4 := f.contentFingerprint
  let s5 := encodeBE 8 f.contentLength
  let s6 := f.rule
  let s7 := f.salt
  let s8 := List.replicate 16 0
  have hwf : writeV2Fields ver f = s0 ++ (s1 ++ (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ (s7 ++ s8))))))) := by
    simp [writeV2Fields, s0, s1, s2, s3, s4, s5, s6, s7, s8, List.append_assoc]
  have hl0 : s0.length = 2 := rfl
  have hl1 : s1.length = 2 := htlen
  have hl2 : s2.length = 8 := encodeBE_length 8 _
  have hl3 : s3.length = 12 := encodeBE_length 12 _
  have hl4 : s4.length = 32 := hcfLen
  have hl5 : s5.length = 8 := encodeBE_length 8 _
  have hl6 : s6.length = 32 := hruleLen
  have hl7 : s7.length = 16 := hsaltLen
  have htake0 : (writeV2Fields ver f).take 2 = s0 := by
    rw [hwf, ← hl0, take_append_exact]
  have hd2 : (writeV2Fields ver f).drop atType = s1 ++ (s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ (s7 ++ s8)))))) := by
    rw [hwf, show atType = s0.length by simp [atType, hl0], drop_append_exact]
  have hd4 : (writeV2Fields ver f).drop atNumber = s2 ++ (s3 ++ (s4 ++ (s5 ++ (s6 ++ (s7 ++ s8))))) := by
    rw [hwf, drop_append_ge _ _ atNumber (by simp [atNumber, hl0]),
      show atNumber - s0.length = s1.length by simp [atNumber, hl0, hl1], drop_append_exact]
  have hd12 : (writeV2Fields ver f).drop atAmount = s3 ++ (s4 ++ (s5 ++ (s6 ++ (s7 ++ s8)))) := by
    rw [show atAmount = atNumber + 8 by decide, ← List.drop_drop, hd4,
      show (8 : Nat) = s2.length by exact hl2.symm, drop_append_exact]
  have hd24 : (writeV2Fields ver f).drop atContentFingerprint = s4 ++ (s5 ++ (s6 ++ (s7 ++ s8))) := by
    rw [show atContentFingerprint = atAmount + 12 by decide, ← List.drop_drop, hd12,
      show (12 : Nat) = s3.length by exact hl3.symm, drop_append_exact]
  have hd56 : (writeV2Fields ver f).drop atContentLength = s5 ++ (s6 ++ (s7 ++ s8)) := by
    rw [show atContentLength = atContentFingerprint + 32 by decide, ← List.drop_drop, hd24,
      show (32 : Nat) = s4.length by exact hl4.symm, drop_append_exact]
  have hd64 : (writeV2Fields ver f).drop atRule = s6 ++ (s7 ++ s8) := by
    rw [show atRule = atContentLength + 8 by decide, ← List.drop_drop, hd56,
      show (8 : Nat) = s5.length by exact hl5.symm, drop_append_exact]
  have hd96 : (writeV2Fields ver f).drop atSalt = s7 ++ s8 := by
    rw [show atSalt = atRule + 32 by decide, ← List.drop_drop, hd64,
      show (32 : Nat) = s6.length by exact hl6.symm, drop_append_exact]
  have hd112 : (writeV2Fields ver f).drop atPadding = s8 := by
    rw [show atPadding = atSalt + 16 by decide, ← List.drop_drop, hd96,
      show (16 : Nat) = s7.length by exact hl7.symm, drop_append_exact]
  have ht_rec : ((writeV2Fields ver f).drop atType).take 2 = s1 := by
    rw [hd2, ← hl1, take_append_exact]
  have hnum_rec : ((writeV2Fields ver f).drop atNumber).take 8 = s2 := by
    rw [hd4, ← hl2, take_append_exact]
  have hamt_rec : ((writeV2Fields ver f).drop atAmount).take 12 = s3 := by
    rw [hd12, ← hl3, take_append_exact]
  have hcf_rec : ((writeV2Fields ver f).drop atContentFingerprint).take 32 = s4 := by
    rw [hd24, ← hl4, take_append_exact]
  have hcl_rec : ((writeV2Fields ver f).drop atContentLength).take 8 = s5 := by
    rw [hd56, ← hl5, take_append_exact]
  have hru_rec : ((writeV2Fields ver f).drop atRule).take 32 = s6 := by
    rw [hd64, ← hl6, take_append_exact]
  have hsa_rec : ((writeV2Fields ver f).drop atSalt).take saltBytes = s7 := by
    rw [hd96, show saltBytes = s7.length by simp [saltBytes, hl7], take_append_exact]
  have hpow8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  have hpow12 : vMax < (256 : Nat) ^ 12 := by decide +kernel
  have hdec_num : decodeBE s2 = f.number := decodeRadix_encodeRadix (by decide) (hpow8.symm ▸ hnum)
  have hdec_amt : decodeBE s3 = f.amount := decodeRadix_encodeRadix (by decide) (Nat.lt_of_le_of_lt hamt hpow12)
  have hdec_cl : decodeBE s5 = f.contentLength := decodeRadix_encodeRadix (by decide) (hpow8.symm ▸ hclen)
  unfold readV2Fields
  rw [if_pos ⟨hlen, hval⟩, htake0, if_pos rfl, ht_rec, if_pos ht, hd112, if_pos rfl,
    hamt_rec, hdec_amt, if_pos hamt, hnum_rec, hdec_num, hcf_rec, hcl_rec, hdec_cl,
    hru_rec, hsa_rec]

theorem writeCapsule_length {c : CapsuleData} (hc : c.Valid) :
    (writeCapsule c).length = capsuleBytes := by
  cases c with
  | empty => simp [writeCapsule]
  | policy addr code ov tag salt params =>
    rcases hc with ⟨ha, _, hco, _, hov, _, hta, _, hsa, _, hplen, _⟩
    simp only [policyAddressBytes, capsuleParamsBytes] at ha hplen
    simp only [writeCapsule, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, ha, hco, hov, hta, hsa, capsuleParamsBytes,
      capsuleTailPad, capsuleBytes]
    omega

theorem readCapsule_writeCapsule {c : CapsuleData} (hc : c.Valid) :
    readCapsule (writeCapsule c) = some c := by
  cases c with
  | empty =>
    unfold readCapsule writeCapsule
    have hlen : (List.replicate capsuleBytes 0).length = capsuleBytes := List.length_replicate
    have hval : ValidBytes (List.replicate capsuleBytes 0) := validBytes_replicate_zero capsuleBytes
    rw [if_pos ⟨hlen, hval⟩]
    have hrep : List.replicate capsuleBytes 0 = capsuleVersionEmpty :: List.replicate (capsuleBytes - 1) 0 := by
      decide
    rw [hrep]
    simp [capsuleVersionEmpty]
  | policy addr code ov tag salt params =>
    have hlen : (writeCapsule (.policy addr code ov tag salt params)).length = capsuleBytes :=
      writeCapsule_length hc
    rcases hc with ⟨ha, hav, hco, hcov, hov, hovv, hta, htav, hsa, hsav, hplen, hparv⟩
    have hval : ValidBytes (writeCapsule (.policy addr code ov tag salt params)) := by
      unfold writeCapsule
      refine validBytes_append (validBytes_append (validBytes_append (validBytes_append
        (validBytes_append (validBytes_append (validBytes_append (validBytes_append
        (validBytes_append ?_ hav) hcov) hovv) htav) hsav) ?_) hparv)
        (validBytes_replicate_zero _)) (validBytes_replicate_zero _)
      · intro x hx; simp at hx; rw [hx]; decide
      · intro x hx; simp at hx; rw [hx]; simp [capsuleParamsBytes] at hplen; omega
    have htail :
        List.replicate (capsuleParamsBytes - params.length) 0 ++ List.replicate capsuleTailPad 0 =
        List.replicate (capsuleParamsBytes - params.length + capsuleTailPad) 0 :=
      replicate_append _ _ 0
    let tail := params ++ List.replicate (capsuleParamsBytes - params.length + capsuleTailPad) 0
    let rest := addr ++ (code ++ (ov ++ (tag ++ (salt ++ (params.length :: tail)))))
    have hform : writeCapsule (.policy addr code ov tag salt params) = capsuleVersion1 :: rest := by
      unfold writeCapsule
      simp only [rest, tail, List.append_assoc, List.cons_append, List.nil_append, htail]
    have hd1 : rest.drop policyAddressBytes = code ++ (ov ++ (tag ++ (salt ++ (params.length :: tail)))) := by
      simp only [rest, ← ha, drop_append_exact]
    have hd2 : rest.drop (policyAddressBytes + 32) = ov ++ (tag ++ (salt ++ (params.length :: tail))) := by
      rw [← List.drop_drop, hd1, ← hco, drop_append_exact]
    have hd3 : rest.drop (policyAddressBytes + 64) = tag ++ (salt ++ (params.length :: tail)) := by
      rw [show policyAddressBytes + 64 = (policyAddressBytes + 32) + 32 by omega,
        ← List.drop_drop, hd2, ← hov, drop_append_exact]
    have hd4 : rest.drop (policyAddressBytes + 96) = salt ++ (params.length :: tail) := by
      rw [show policyAddressBytes + 96 = (policyAddressBytes + 64) + 32 by omega,
        ← List.drop_drop, hd3, ← hta, drop_append_exact]
    have hd5 : rest.drop (policyAddressBytes + 32 + 32 + 32 + 32) = params.length :: tail := by
      rw [show policyAddressBytes + 32 + 32 + 32 + 32 = (policyAddressBytes + 96) + 32 by omega,
        ← List.drop_drop, hd4, ← hsa, drop_append_exact]
    unfold readCapsule
    rw [if_pos ⟨hlen, hval⟩, hform]
    have hne0 : capsuleVersion1 ≠ capsuleVersionEmpty := by decide
    simp only [hne0, ↓reduceIte, hd5, hplen, tail, drop_append_exact, take_append_exact]
    rw [show rest.take policyAddressBytes = addr by simp only [rest, ← ha, take_append_exact],
      hd1, show (code ++ (ov ++ (tag ++ (salt ++ (params.length :: tail))))).take 32 = code by
        rw [← hco, take_append_exact],
      hd2, show (ov ++ (tag ++ (salt ++ (params.length :: tail)))).take 32 = ov by
        rw [← hov, take_append_exact],
      hd3, show (tag ++ (salt ++ (params.length :: tail))).take 32 = tag by
        rw [← hta, take_append_exact],
      hd4, show (salt ++ (params.length :: tail)).take 32 = salt by
        rw [← hsa, take_append_exact]]

theorem writeV3Plaintext_length {f : NoteFields} {c : CapsuleData}
    (hf : f.Valid) (hc : c.Valid) :
    (writeV3Plaintext f c).length = notePlaintextBytes := by
  simp [writeV3Plaintext, writeV2Fields_length hf, writeCapsule_length hc,
    noteV2PlaintextBytes, capsuleBytes, notePlaintextBytes]

theorem sealedV3Note_length {nonce ct tag : List Nat}
    (hn : nonce.length = noteNonceBytes)
    (hct : ct.length = notePlaintextBytes)
    (htag : tag.length = noteTagBytes) :
    (sealNote nonce ct tag).length = noteBytes := by
  simp [sealNote, hn, hct, htag, noteNonceBytes, notePlaintextBytes, noteTagBytes, noteBytes]

theorem sealedV2RevealNote_length {nonce ct tag : List Nat}
    (hn : nonce.length = noteNonceBytes)
    (hct : ct.length = noteV2PlaintextBytes)
    (htag : tag.length = noteTagBytes) :
    (sealNote nonce ct tag).length = revealNoteBytes := by
  simp [sealNote, hn, hct, htag, noteNonceBytes, noteV2PlaintextBytes, noteTagBytes, revealNoteBytes]

theorem paddedRevealNote_length {noteV2 : List Nat} (hv2 : noteV2.length = revealNoteBytes) :
    (padRevealNote noteV2).length = noteBytes := by
  simp [padRevealNote, hv2, revealNoteBytes, capsuleBytes, noteBytes]

theorem unpadRevealNote_padRevealNote {noteV2 : List Nat} (hv2 : noteV2.length = revealNoteBytes) :
    unpadRevealNote (padRevealNote noteV2) = some noteV2 := by
  unfold unpadRevealNote padRevealNote
  have hlen : (noteV2 ++ List.replicate capsuleBytes 0).length = noteBytes :=
    paddedRevealNote_length hv2
  have hdrop : (noteV2 ++ List.replicate capsuleBytes 0).drop revealNoteBytes =
      List.replicate capsuleBytes 0 := by
    rw [← hv2, drop_append_exact]
  have htake : (noteV2 ++ List.replicate capsuleBytes 0).take revealNoteBytes = noteV2 := by
    rw [← hv2, take_append_exact]
  rw [if_pos ⟨hlen, hdrop⟩, htake]

theorem unpadRevealNote_rejects_nonzero_pad {note : List Nat} {x : Nat}
    (hmem : x ∈ note.drop revealNoteBytes) (hne : x ≠ 0) :
    unpadRevealNote note = none := by
  unfold unpadRevealNote
  split
  · rename_i h
    rw [h.2, List.mem_replicate] at hmem
    exact absurd hmem.2 hne
  · rfl

-- Zero length side-channel: any two tree notes (v3 coin empty, v3 coin with Guard policy
-- of arbitrary param length 0..64, v3 data of any content length, or padded v2 reveal)
-- occupy the exact same 380-byte wire slot.
inductive TreeNote
  | v3 (f : NoteFields) (c : CapsuleData) (nonce ct tag : List Nat)
      (hf : f.Valid) (hc : c.Valid)
      (hn : nonce.length = noteNonceBytes)
      (hct : ct.length = (writeV3Plaintext f c).length)
      (htag : tag.length = noteTagBytes)
  | paddedV2 (f : NoteFields) (nonce ct tag : List Nat)
      (hf : f.Valid)
      (hn : nonce.length = noteNonceBytes)
      (hct : ct.length = (writeV2Fields noteVersion2 f).length)
      (htag : tag.length = noteTagBytes)

def TreeNote.wire : TreeNote → List Nat
  | .v3 _ _ nonce ct tag _ _ _ _ _ => sealNote nonce ct tag
  | .paddedV2 _ nonce ct tag _ _ _ _ => padRevealNote (sealNote nonce ct tag)

theorem treeNote_fixed_length (n : TreeNote) : n.wire.length = noteBytes := by
  cases n with
  | v3 f c nonce ct tag hf hc hn hct htag =>
    have hct' : ct.length = notePlaintextBytes := hct.trans (writeV3Plaintext_length hf hc)
    exact sealedV3Note_length hn hct' htag
  | paddedV2 f nonce ct tag hf hn hct htag =>
    have hct' : ct.length = noteV2PlaintextBytes := hct.trans (writeV2Fields_length hf)
    exact paddedRevealNote_length (sealedV2RevealNote_length hn hct' htag)

theorem zero_length_side_channel (n₁ n₂ : TreeNote) :
    n₁.wire.length = 380 ∧ n₂.wire.length = 380 ∧ n₁.wire.length = n₂.wire.length := by
  have h1 := treeNote_fixed_length n₁
  have h2 := treeNote_fixed_length n₂
  simp only [noteBytes] at h1 h2
  exact ⟨h1, h2, h1.trans h2.symm⟩

theorem saltedCommitPayload_length {fp salt note tag : List Nat}
    (hfp : fp.length = 32) (hsalt : salt.length = saltBytes)
    (hnote : note.length = noteBytes) (htag : tag.length = indexLookupTagBytes) :
    (saltedCommitPayload fp salt note tag).length = saltedCommitDataBytes := by
  simp [saltedCommitPayload, saltedCommitVersion, hfp, hsalt, hnote, htag,
    saltBytes, noteBytes, indexLookupTagBytes, saltedCommitDataBytes]

-- Associated data (`chain_id || C`): exact 40-byte width and injectivity.
theorem noteAssociatedData_length {chainId : Nat} {leaf : List Nat} (hl : leaf.length = 32) :
    (noteAssociatedData chainId leaf).length = noteAssociatedDataBytes := by
  simp [noteAssociatedData, encodeBE_length, hl, noteAssociatedDataBytes]

theorem noteAssociatedData_injective {c₁ c₂ : Nat} {l₁ l₂ : List Nat}
    (hc₁ : c₁ < 2 ^ 64) (hc₂ : c₂ < 2 ^ 64) :
    noteAssociatedData c₁ l₁ = noteAssociatedData c₂ l₂ ↔ c₁ = c₂ ∧ l₁ = l₂ := by
  constructor
  · intro heq
    have ⟨hc, hl⟩ := List.append_inj heq (by simp [encodeBE_length])
    have hpow : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    exact ⟨encodeBE_injective (hpow.symm ▸ hc₁) (hpow.symm ▸ hc₂) hc, hl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

-- Nonce framing: 3-byte derived prefix ++ 9-byte random suffix = 12-byte ChaCha20-Poly1305 nonce.
theorem makeNonce_length_and_split {p r : List Nat}
    (hp : p.length = noncePrefixBytes) (hr : r.length = nonceRandomBytes) :
    (makeNonce p r).length = noteNonceBytes ∧
    (makeNonce p r).take noncePrefixBytes = p ∧
    (makeNonce p r).drop noncePrefixBytes = r := by
  refine ⟨?_, ?_, ?_⟩
  · simp [makeNonce, hp, hr, noncePrefixBytes, nonceRandomBytes, noteNonceBytes]
  · rw [makeNonce, ← hp, take_append_exact]
  · rw [makeNonce, ← hp, drop_append_exact]

theorem makeNonce_injective {p₁ p₂ r₁ r₂ : List Nat}
    (hp₁ : p₁.length = noncePrefixBytes) (hp₂ : p₂.length = noncePrefixBytes) :
    makeNonce p₁ r₁ = makeNonce p₂ r₂ ↔ p₁ = p₂ ∧ r₁ = r₂ := by
  constructor
  · intro heq
    exact List.append_inj heq (hp₁.trans hp₂.symm)
  · rintro ⟨rfl, rfl⟩
    rfl

theorem noncePrefix_preserved {p r ct tag : List Nat} (hp : p.length = noncePrefixBytes) :
    (sealNote (makeNonce p r) ct tag).take noncePrefixBytes = p := by
  simp only [sealNote, makeNonce, List.append_assoc]
  rw [← hp, take_append_exact]

theorem noncePrefix_label_disjoint_lookup_label :
    tagNoteTag ≠ tagNoteLookup ∧
    ∀ kn₁ kn₂ i₁ i₂, noteTagPreimage kn₁ i₁ ≠ noteLookupPreimage kn₂ i₂ :=
  ⟨by decide, fun kn₁ kn₂ i₁ i₂ => noteTag_disjoint_noteLookup kn₁ kn₂ i₁ i₂⟩

-- Bucket bit bounds (`note_tag::bucket_bits`).
theorem bucketBits_le_max (n : Nat) : bucketBits n ≤ maxBucketBits := by
  unfold bucketBits
  split
  · simp [maxBucketBits]
  · exact Nat.min_le_right _ _

theorem bucketBits_zero_below_8192 {n : Nat} (hn : n < 8192) : bucketBits n = 0 := by
  unfold bucketBits
  split
  · rfl
  · rename_i hne
    have hq : n / minBucketNotes = 1 := by
      simp only [minBucketNotes] at hne ⊢
      omega
    rw [hq]
    decide

-- Exact finite sample space counting and combinatorial birthday nonce-collision bound.
theorem nonceSuffixSpace_eq : nonceSuffixSpace = 2 ^ 72 := by decide +kernel

theorem allTuples_length (N q : Nat) : (allTuples N q).length = N ^ q := by
  induction q with
  | zero => simp [allTuples]
  | succ q ih =>
    simp only [allTuples, List.length_flatMap, List.length_map, List.length_range]
    have hsum : (List.map (fun _ => N) (allTuples N q)).sum = (allTuples N q).length * N := by
      induction (allTuples N q) with
      | nil => simp
      | cons _ tl iht => simp [iht, Nat.succ_mul, Nat.add_comm]
    rw [hsum, ih, Nat.pow_succ]

private theorem allTuples_mem_info {N q : Nat} {xs : List Nat} (hx : xs ∈ allTuples N q) :
    xs.length = q ∧ ∀ a ∈ xs, a < N := by
  induction q generalizing xs with
  | zero =>
    simp only [allTuples, List.mem_singleton] at hx
    rw [hx]
    simp
  | succ q ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨ys, hys, x, hxN, rfl⟩
    rcases ih hys with ⟨hlen, hmem⟩
    refine ⟨by simp [hlen], ?_⟩
    intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hmem a ha
    · exact hxN

private theorem filter_ne_length {zs : List Nat} {a : Nat} (hnd : zs.Nodup) (ha : a ∈ zs) :
    (zs.filter (fun y => decide (y ≠ a))).length + 1 = zs.length := by
  induction zs with
  | nil => simp at ha
  | cons z rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hzn, hrest⟩
    by_cases hza : z = a
    · subst hza
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      have hkeep : rest.filter (fun y => decide (y ≠ z)) = rest := by
        rw [List.filter_eq_self]
        intro y hy
        simp only [decide_eq_true_eq]
        intro heq
        exact hzn (heq ▸ hy)
      rw [hkeep]
    · have ha_rest : a ∈ rest := by
        simp only [List.mem_cons] at ha
        exact ha.resolve_left (Ne.symm hza)
      simp only [List.filter_cons, decide_eq_true hza, ↓reduceIte, List.length_cons]
      have := ih hrest ha_rest
      omega

private theorem filter_notin_length {ys xs : List Nat}
    (hy : ys.Nodup) (hx : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) :
    (ys.filter (fun y => decide (y ∉ xs))).length + xs.length = ys.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hx
    rcases hx with ⟨han, has⟩
    have ha_ys : a ∈ ys := hsub a (by simp)
    have has_sub : ∀ x ∈ as, x ∈ ys := fun x hx => hsub x (by simp [hx])
    have hih := ih has has_sub
    let zs := ys.filter (fun y => decide (y ∉ as))
    have hzs_len : zs.length + as.length = ys.length := hih
    have hzs_nd : zs.Nodup := hy.filter _
    have ha_zs : a ∈ zs := List.mem_filter.2 ⟨ha_ys, by simp [han]⟩
    have hfilt : ys.filter (fun y => decide (y ∉ a :: as)) = zs.filter (fun y => decide (y ≠ a)) := by
      simp only [zs, List.filter_filter]
      congr 1
      funext y
      by_cases hya : y = a <;> by_cases hyas : y ∈ as <;> simp [hya, hyas]
    rw [hfilt, List.length_cons]
    have hstep := filter_ne_length hzs_nd ha_zs
    omega

private theorem nodup_snoc_iff {xs : List Nat} {x : Nat} :
    (xs ++ [x]).Nodup ↔ xs.Nodup ∧ x ∉ xs := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or, ih]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h3⟩, Ne.symm h2, h4⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩
      exact ⟨⟨h1, Ne.symm h2⟩, h3, h4⟩

theorem allTuples_nodup_count (N q : Nat) :
    ((allTuples N q).filter (fun xs => decide xs.Nodup)).length = fallingFact N q := by
  induction q with
  | zero => simp [allTuples, fallingFact]
  | succ q ih =>
    simp only [allTuples, List.filter_flatMap, List.length_flatMap, fallingFact]
    have hsum : ∀ (ls : List (List Nat)),
        (∀ xs ∈ ls, xs.length = q ∧ ∀ a ∈ xs, a < N) →
        (ls.map (fun xs => (((List.range N).map (fun x => xs ++ [x])).filter
          (fun ys => decide ys.Nodup)).length)).sum =
        (ls.filter (fun xs => decide xs.Nodup)).length * (N - q) := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons xs rest ihr =>
        have hxs := hls xs (by simp)
        have hrest : ∀ ys ∈ rest, ys.length = q ∧ ∀ a ∈ ys, a < N :=
          fun ys hy => hls ys (by simp [hy])
        rw [List.map_cons, List.sum_cons, ihr hrest, List.filter_cons]
        have hinner : (((List.range N).map (fun x => xs ++ [x])).filter
            (fun ys => decide ys.Nodup)).length =
            if xs.Nodup then N - q else 0 := by
          rw [List.filter_map, List.length_map]
          dsimp only [Function.comp_def]
          by_cases hnd : xs.Nodup
          · rw [if_pos hnd]
            have hpred : (fun x => decide (xs ++ [x]).Nodup) = (fun x => decide (x ∉ xs)) := by
              funext x
              by_cases hx : x ∈ xs <;> simp [nodup_snoc_iff, hnd, hx]
            rw [hpred]
            have hsub : ∀ a ∈ xs, a ∈ List.range N := fun a ha =>
              List.mem_range.2 (hxs.2 a ha)
            have hcnt := filter_notin_length List.nodup_range hnd hsub
            rw [List.length_range, hxs.1] at hcnt
            omega
          · rw [if_neg hnd]
            have hfalse : ((List.range N).filter (fun x => decide (xs ++ [x]).Nodup)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x _
              simp [nodup_snoc_iff, hnd]
            rw [hfalse]
            rfl
        rw [hinner]
        by_cases hnd : xs.Nodup
        · simp only [hnd, decide_true, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
          rw [Nat.add_comm]
        · simp [hnd]
    rw [hsum (allTuples N q) (fun xs hx => allTuples_mem_info hx), ih]

theorem fallingFact_le_pow (N q : Nat) : fallingFact N q ≤ N ^ q := by
  induction q with
  | zero => simp [fallingFact]
  | succ q ih =>
    rw [fallingFact, Nat.pow_succ]
    exact Nat.mul_le_mul ih (Nat.sub_le N q)

theorem pairCount_double (q : Nat) : 2 * pairCount q = q * (q - 1) := by
  unfold pairCount
  have heven : q * (q - 1) % 2 = 0 := by
    cases q with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.mul_mod]
      have : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rcases this with h | h <;> simp [Nat.add_mod, h]
  omega

-- Universal combinatorial birthday upper bound:
--   (N^q - fallingFact N q) / N^q ≤ q * (q - 1) / (2 * N)
-- written in exact integer arithmetic over `Nat`.
theorem birthday_collision_bound (N q : Nat) (hN : 0 < N) :
    2 * N * (N ^ q - fallingFact N q) ≤ q * (q - 1) * N ^ q := by
  induction q with
  | zero => simp [fallingFact]
  | succ q ih =>
    by_cases hqN : q < N
    · have hle : fallingFact N q ≤ N ^ q := fallingFact_le_pow N q
      have hstep : N ^ (q + 1) - fallingFact N (q + 1) ≤
          N * (N ^ q - fallingFact N q) + q * N ^ q := by
        rw [Nat.pow_succ, fallingFact, Nat.mul_sub, Nat.mul_comm (N ^ q) N]
        have hsub : fallingFact N q * q ≤ fallingFact N q * N :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hqN)
        have hfn : fallingFact N q * N ≤ N * N ^ q := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left N hle
        have hqle : fallingFact N q * q ≤ q * N ^ q := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left q hle
        have hmul_sub : N * (N ^ q - fallingFact N q) = N * N ^ q - fallingFact N q * N := by
          rw [Nat.mul_sub, Nat.mul_comm (fallingFact N q) N]
        rw [hmul_sub]
        omega
      have h1 : 2 * N * (N ^ (q + 1) - fallingFact N (q + 1)) ≤
          N * (2 * N * (N ^ q - fallingFact N q)) + 2 * q * (N ^ q * N) := by
        have hm := Nat.mul_le_mul_left (2 * N) hstep
        rw [Nat.mul_add] at hm
        have ha : 2 * N * (N * (N ^ q - fallingFact N q)) =
            N * (2 * N * (N ^ q - fallingFact N q)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 * N) N, Nat.mul_assoc]
        have hb : 2 * N * (q * N ^ q) = 2 * q * (N ^ q * N) := by
          have hb1 : 2 * N * (q * N ^ q) = 2 * (N * (q * N ^ q)) := Nat.mul_assoc _ _ _
          have hb2 : 2 * (N * (q * N ^ q)) = 2 * (q * (N ^ q * N)) := by
            congr 1; rw [← Nat.mul_assoc, Nat.mul_comm N q, Nat.mul_assoc, Nat.mul_comm N (N ^ q)]
          rw [hb1, hb2, ← Nat.mul_assoc]
        rw [ha, hb] at hm
        exact hm
      have h2 : N * (2 * N * (N ^ q - fallingFact N q)) ≤ N * (q * (q - 1) * N ^ q) :=
        Nat.mul_le_mul_left N ih
      have h3 : N * (q * (q - 1) * N ^ q) + 2 * q * (N ^ q * N) =
          (q + 1) * q * (N ^ q * N) := by
        have hNcomm : N * (q * (q - 1) * N ^ q) = q * (q - 1) * (N ^ q * N) := by
          rw [← Nat.mul_assoc, Nat.mul_comm N (q * (q - 1)), Nat.mul_assoc, Nat.mul_comm N (N ^ q)]
        rw [hNcomm, ← Nat.add_mul]
        congr 1
        cases q with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          rw [Nat.mul_comm 2 (m + 1), ← Nat.mul_add, Nat.mul_comm (m + 1) (m + 2)]
      have h4 : 2 * N * (N ^ (q + 1) - fallingFact N (q + 1)) ≤ (q + 1) * q * (N ^ q * N) := by
        calc 2 * N * (N ^ (q + 1) - fallingFact N (q + 1))
            ≤ N * (2 * N * (N ^ q - fallingFact N q)) + 2 * q * (N ^ q * N) := h1
          _ ≤ N * (q * (q - 1) * N ^ q) + 2 * q * (N ^ q * N) := Nat.add_le_add_right h2 _
          _ = (q + 1) * q * (N ^ q * N) := h3
      rw [Nat.add_sub_cancel, Nat.pow_succ]
      exact h4
    · have hzero : fallingFact N (q + 1) = 0 := by
        rw [fallingFact, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hqN), Nat.mul_zero]
      rw [hzero, Nat.sub_zero, Nat.add_sub_cancel]
      have hge : 2 * N ≤ (q + 1) * q := by
        have hNq : N ≤ q := Nat.le_of_not_lt hqN
        have h1 : 2 ≤ q + 1 := by omega
        exact Nat.mul_le_mul h1 hNq
      exact Nat.mul_le_mul_right (N ^ (q + 1)) hge

theorem nonce_birthday_bound (q : Nat) :
    2 * nonceSuffixSpace * (nonceSuffixSpace ^ q - fallingFact nonceSuffixSpace q) ≤
      q * (q - 1) * nonceSuffixSpace ^ q :=
  birthday_collision_bound nonceSuffixSpace q (by decide +kernel)

-- Concrete bounds for a single (k_note, 3-byte prefix) group:
--   - after 2^20 (>1M) fresh encryptions, collision probability < 2^-32;
--   - at the half-birthday scale q = 2^36, q*(q-1) < 2^72 (probability < 1/2).
theorem nonce_birthday_concrete_thresholds :
    (2 ^ 20) * (2 ^ 20 - 1) * (2 ^ 32) < 2 * nonceSuffixSpace ∧
    (2 ^ 36) * (2 ^ 36 - 1) < nonceSuffixSpace := by
  decide +kernel

end Ghost.ClientCrypto

#print axioms Ghost.ClientCrypto.note_size_equations
#print axioms Ghost.ClientCrypto.writeV2Fields_length
#print axioms Ghost.ClientCrypto.readV2Fields_writeV2Fields
#print axioms Ghost.ClientCrypto.writeCapsule_length
#print axioms Ghost.ClientCrypto.readCapsule_writeCapsule
#print axioms Ghost.ClientCrypto.writeV3Plaintext_length
#print axioms Ghost.ClientCrypto.sealedV3Note_length
#print axioms Ghost.ClientCrypto.sealedV2RevealNote_length
#print axioms Ghost.ClientCrypto.paddedRevealNote_length
#print axioms Ghost.ClientCrypto.unpadRevealNote_padRevealNote
#print axioms Ghost.ClientCrypto.unpadRevealNote_rejects_nonzero_pad
#print axioms Ghost.ClientCrypto.treeNote_fixed_length
#print axioms Ghost.ClientCrypto.zero_length_side_channel
#print axioms Ghost.ClientCrypto.saltedCommitPayload_length
#print axioms Ghost.ClientCrypto.noteAssociatedData_length
#print axioms Ghost.ClientCrypto.noteAssociatedData_injective
#print axioms Ghost.ClientCrypto.makeNonce_length_and_split
#print axioms Ghost.ClientCrypto.makeNonce_injective
#print axioms Ghost.ClientCrypto.noncePrefix_preserved
#print axioms Ghost.ClientCrypto.noncePrefix_label_disjoint_lookup_label
#print axioms Ghost.ClientCrypto.bucketBits_le_max
#print axioms Ghost.ClientCrypto.bucketBits_zero_below_8192
#print axioms Ghost.ClientCrypto.nonceSuffixSpace_eq
#print axioms Ghost.ClientCrypto.allTuples_length
#print axioms Ghost.ClientCrypto.allTuples_nodup_count
#print axioms Ghost.ClientCrypto.fallingFact_le_pow
#print axioms Ghost.ClientCrypto.pairCount_double
#print axioms Ghost.ClientCrypto.birthday_collision_bound
#print axioms Ghost.ClientCrypto.nonce_birthday_bound
#print axioms Ghost.ClientCrypto.nonce_birthday_concrete_thresholds
