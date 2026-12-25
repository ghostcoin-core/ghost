import Std
import ClientCryptoLayout
import DomainSeparation
import KeyEncoding
import NoteFraming
import ClientCryptoRows

namespace Ghost.ClientCrypto

def checkKeyRow (row : KeyRow) : Bool :=
  let wChk := fun _ : Nat => row.wordCheck
  let dChk := fun _ : List Nat => row.digitCheck
  let flipsRejected := (List.range 8).all (fun bit =>
    decide (decodeWords wChk (encodeRadix wordlistLen wordCount
      (flipBit (row.secret * 256 + row.wordCheck) bit)) = none))
  let badDigitChk := (row.digitCheck + 1) % digitCheckModulus
  let digitFlipRejected := decide (decodeDigits dChk
    (encodeRadix 10 secretDigits row.secret ++ encodeRadix 10 digitGroupSize badDigitChk) = none)
  decide (row.secret < secretSpace) &&
  decide (row.wordCheck < 256) &&
  decide (row.digitCheck < digitCheckModulus) &&
  decide (encodeWords wChk row.secret = row.words) &&
  decide (decodeWords wChk row.words = some row.secret) &&
  decide (encodeDigits dChk row.secret = row.digits) &&
  decide (decodeDigits dChk row.digits = some row.secret) &&
  flipsRejected &&
  digitFlipRejected

def checkNoteRow (row : NoteRow) : Bool :=
  decide (row.treeWireLen = noteBytes) &&
  decide (row.noncePrefixLen = noncePrefixBytes) &&
  if row.noteVersion = noteVersion3 then
    decide (row.plaintextLen = notePlaintextBytes ∧ row.rawWireLen = noteBytes ∧
      row.paramsLen ≤ capsuleParamsBytes)
  else if row.noteVersion = noteVersion2 then
    decide (row.plaintextLen = noteV2PlaintextBytes ∧ row.rawWireLen = revealNoteBytes)
  else
    false

theorem observedKeys_verified :
    observedKeys.length = 6 ∧ observedKeys.all checkKeyRow = true := by
  decide +kernel

theorem observedNotes_verified :
    observedNotes.length = 7 ∧ observedNotes.all checkNoteRow = true := by
  decide +kernel

theorem observedBucketBits_verified :
    observedBucketBits.length = 8 ∧
    observedBucketBits.all (fun p => decide (bucketBits p.1 = p.2)) = true := by
  decide +kernel

theorem observedAccountSchemes_verified :
    observedAccountSchemes.length = 3 ∧
    observedAccountSchemes.all (fun p => decide (accountScheme p.1 = p.2)) = true := by
  decide +kernel

theorem observedRoleCount : allRoles.length = 44 := by decide

end Ghost.ClientCrypto

#print axioms Ghost.ClientCrypto.observedKeys_verified
#print axioms Ghost.ClientCrypto.observedNotes_verified
#print axioms Ghost.ClientCrypto.observedBucketBits_verified
#print axioms Ghost.ClientCrypto.observedAccountSchemes_verified
#print axioms Ghost.ClientCrypto.observedRoleCount
