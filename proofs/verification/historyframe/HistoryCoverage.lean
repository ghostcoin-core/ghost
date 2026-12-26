import HistoryFrameWrite

namespace Ghost.HistoryFrame
open Ghost.Range

inductive Reply where
  | io (code : Nat)
  | absent
  | value (bytes : Bytes)
  deriving DecidableEq

-- Observations supplied under the history lock. The canonical hash is
-- the reply from rawdb at the stored head height. The anchor names the
-- entry passed to ReadGhostTreeBlock by the caller.
structure Store where
  head : Reply
  canonical : Bytes
  anchor : Reply
  deriving DecidableEq

inductive Action where
  | head
  | canonical (height : Nat)
  | anchor
  deriving DecidableEq

structure Report (α : Type) where
  reads : List Action
  result : Result α
  deriving DecidableEq

def Report.map {α β : Type} (f : α → β) (r : Report α) : Report β :=
  ⟨r.reads,r.result.map f⟩

def gate (s : Store) (number : Nat) : Report Bytes :=
  match s.head with
  | .io e => ⟨[.head],.error (.io e)⟩
  | .absent => ⟨[.head],.error .noHead⟩
  | .value head =>
    if badHead head.length then ⟨[.head],.error (.headLength head.length)⟩
    else
      let tip := numberOf head
      if behind tip number then ⟨[.head],.error (.tooLow tip)⟩
      else if s.canonical ≠ payload head then
        ⟨[.head,.canonical tip],.error (.noncanonical tip)⟩
      else
        let result := match s.anchor with
          | .io e => Result.error (.io e)
          | .absent => .error .unapplied
          | .value b => .ok b
        ⟨[.head,.canonical tip,.anchor],result⟩

def checked {α : Type} (decode : Bytes → Result (Nat × α)) (number : Nat)
    (raw : Report Bytes) : Report α :=
  let result := match raw.result with
    | .error e => Result.error e
    | .ok enc =>
      match decode enc with
      | .error e => .error e
      | .ok (applied,value) =>
        if wrongNumber applied number then .error (.mismatch applied)
        else .ok value
  ⟨raw.reads,result⟩

def coveredBlock (s : Store) (number : Nat) := checked blockFrame number (gate s number)

def coveredSlots (s : Store) (number : Nat) := (coveredBlock s number).map decodeSlots

def covers (s : Store) (number : Nat) := (coveredBlock s number).map (fun _ => ())

def previousSlots (s : Store) (number : Nat) := checked oldDecode number (gate s number)

def previousCovers (s : Store) (number : Nat) := (previousSlots s number).map (fun _ => ())

theorem sameSlotReport (s : Store) (number : Nat) :
    coveredSlots s number = previousSlots s number := by
  unfold coveredSlots coveredBlock previousSlots
  generalize gate s number = raw
  cases h : raw.result with
  | error e => simp [Report.map,checked,h,Result.map]
  | ok enc =>
    simp only [Report.map,checked,h,← sameDecode,decodeBlock]
    cases blockFrame enc with
    | error e => rfl
    | ok x =>
      obtain ⟨height,b⟩ := x
      cases hx : wrongNumber height number <;> simp [Result.map,hx]

theorem sameCoverage (s : Store) (number : Nat) :
    covers s number = previousCovers s number := by
  rw [previousCovers,← sameSlotReport,covers,coveredSlots]
  generalize coveredBlock s number = frame
  cases frame with
  | mk reads result => cases result <;> rfl

theorem noHead (s : Store) (number : Nat) (absent : s.head = .absent) :
    covers s number = ⟨[.head],.error .noHead⟩ := by
  simp [covers,coveredBlock,checked,Report.map,Result.map,gate,absent]

theorem invalidHead (s : Store) (number : Nat) (head : Bytes)
    (read : s.head = .value head) (bad : head.length ≠ 40) :
    covers s number = ⟨[.head],.error (.headLength head.length)⟩ := by
  simp [covers,coveredBlock,checked,Report.map,Result.map,gate,read,badHead,headSize,bad]

theorem lowHead (s : Store) (number : Nat) (head : Bytes)
    (read : s.head = .value head) (valid : head.length = 40) (low : numberOf head < number) :
    covers s number = ⟨[.head],.error (.tooLow (numberOf head))⟩ := by
  simp [covers,coveredBlock,checked,Report.map,Result.map,gate,read,badHead,headSize,valid,behind,low]

theorem staleHead (s : Store) (number : Nat) (head : Bytes)
    (read : s.head = .value head) (valid : head.length = 40) (live : number ≤ numberOf head)
    (stale : s.canonical ≠ payload head) :
    covers s number = ⟨[.head,.canonical (numberOf head)],.error (.noncanonical (numberOf head))⟩ := by
  simp [covers,coveredBlock,checked,Report.map,Result.map,gate,read,badHead,headSize,valid,
    behind,Nat.not_lt_of_le live,stale]

theorem readEntry (s : Store) (number : Nat) (head : Bytes)
    (read : s.head = .value head) (valid : head.length = 40) (live : number ≤ numberOf head)
    (current : s.canonical = payload head) :
    gate s number = ⟨[.head,.canonical (numberOf head),.anchor],
      match s.anchor with
      | .io e => .error (.io e)
      | .absent => .error .unapplied
      | .value b => .ok b⟩ := by
  simp [gate,read,badHead,headSize,valid,behind,Nat.not_lt_of_le live,current]

theorem gateError (s : Store) (number : Nat) (e : Failure) (bad : (gate s number).result = .error e) :
    coveredSlots s number = ⟨(gate s number).reads,.error e⟩ ∧
    covers s number = ⟨(gate s number).reads,.error e⟩ := by
  simp [coveredSlots,covers,coveredBlock,checked,bad,Report.map,Result.map]

theorem malformedBeforeNumber (s : Store) (number : Nat) (enc : Bytes)
    (found : (gate s number).result = .ok enc) (bad : badSize enc.length) :
    coveredBlock s number = ⟨(gate s number).reads,.error (.entryLength enc.length)⟩ := by
  simp [coveredBlock,checked,found,blockFrame,bad]

theorem wrongHeight (s : Store) (number : Nat) (enc : Bytes)
    (found : (gate s number).result = .ok enc) (valid : badSize enc.length = false)
    (wrong : numberOf enc ≠ number) :
    coveredBlock s number = ⟨(gate s number).reads,.error (.mismatch (numberOf enc))⟩ := by
  simp [coveredBlock,checked,found,blockFrame,valid,wrongNumber,wrong]

theorem acceptedIff (s : Store) (number : Nat) :
    (covers s number).result = .ok () ↔
      ∃ enc, (gate s number).result = .ok enc ∧ badSize enc.length = false ∧ numberOf enc = number := by
  cases h : (gate s number).result with
  | error e => simp [covers,Report.map,coveredBlock,checked,h,Result.map]
  | ok enc =>
    cases valid : badSize enc.length <;> by_cases eq : numberOf enc = number <;>
      simp [covers,Report.map,coveredBlock,checked,h,blockFrame,valid,Result.map,wrongNumber,eq]

theorem fullCount (s : Store) (number : Nat) (b : Bytes)
    (valid : (coveredBlock s number).result = .ok b) :
    (covers s number).result = .ok () ∧
    (coveredSlots s number).result = .ok (decodeSlots b) ∧
    ((decodeSlots b).getD []).length = rowCount b.length := by
  simp [covers,coveredSlots,Report.map,valid,Result.map]
  unfold decodeSlots
  split
  · rename_i empty
    simp [empty,rowCount]
  · simp [outputSize]

theorem writtenCoverage (tip number : Nat) (hash : Bytes) (slots : List Slot)
    (fits : tip < 256^8) (live : number ≤ tip) (width : hash.length = 32) (valid : Valid slots) :
    let s : Store := ⟨.value (be 8 tip ++ hash),hash,.value (encode number slots)⟩
    covers s number = ⟨[.head,.canonical tip,.anchor],.ok ()⟩ ∧
    coveredSlots s number = ⟨[.head,.canonical tip,.anchor],.ok (nilOrSlots slots)⟩ := by
  have head : numberOf (be 8 tip ++ hash) = tip := by
    rw [numberOf,show headerSize = 8 by rfl,List.take_left' (sizeOfBE 8 tip),readBE fits]
  have key : payload (be 8 tip ++ hash) = hash := List.drop_left' (sizeOfBE 8 tip)
  have ok := headerRead number slots (Nat.lt_of_le_of_lt live fits)
  simp [covers,coveredSlots,Report.map,Result.map,coveredBlock,checked,gate,badHead,headSize,
    sizeOfBE,width,head,behind,Nat.not_lt_of_le live,key,ok,wrongNumber,readAll _ valid]

#print axioms sameSlotReport
#print axioms sameCoverage
#print axioms noHead
#print axioms invalidHead
#print axioms lowHead
#print axioms staleHead
#print axioms readEntry
#print axioms gateError
#print axioms malformedBeforeNumber
#print axioms wrongHeight
#print axioms acceptedIff
#print axioms fullCount
#print axioms writtenCoverage

end Ghost.HistoryFrame
