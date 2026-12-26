import FundingCallers
import FundingEnvelope

namespace Ghost.Funding

def genesis (b : UInt8) : Bytes := List.replicate 32 b
def payer : Bytes := List.replicate 20 2

structure Offer where
  data : Bool
  chain : Nat
  value : Nat
  count : Nat
  terms : Terms
  observed : Result Fault (Nat × Nat × Nat)

def offerPayload (n : Nat) : Bytes := List.replicate n 1 ++ List.replicate (446 - n) 0

theorem fixtureCharge (n : Nat) (h : n ≤ 446) : payloadGas (offerPayload n) = 1784 + 12*n := by
  rw [charge]
  simp [nonzero,offerPayload]
  omega

def longSize (n : Nat) := headerSize n + n

theorem compactFrame (tx : Tx) (s : Nat) (key sig : Bytes)
    (keyWidth : key.length ≠ 1) (sigWidth : sig.length ≠ 1) :
    frameSize tx s key sig = encodedSize tx s (longSize key.length) (longSize sig.length) := by
  simp [frameSize,stringSize,keyWidth,sigWidth,longSize]

def simulate (o : Offer) : Result Fault (Nat × Nat × Nat) :=
  let payload := offerPayload o.count
  let i := if o.data then dataIntent o.chain payload else coinIntent o.chain o.value payload
  match quoteWith i o.terms (1784 + 12 * o.count) with
  | .error e => .error e
  | .ok r =>
    let (k,sig) := (wireWidths r.terms.scheme).getD (0,0)
    .ok (r.tx.gas, r.debit, encodedSize r.tx r.terms.scheme (longSize k) (longSize sig))

def checkOffer (o : Offer) := decide (o.count ≤ 446 ∧ simulate o = o.observed)

#print axioms fixtureCharge
#print axioms compactFrame

def standard (scheme : Nat) : Terms := ⟨7,genesis 1,payer,scheme,23,3,7,max128⟩
def base : Intent := coinIntent 7 17 (offerPayload 0)

structure Response where
  scheme : Nat
  size : Nat
  answer : Option (Domain × Decoded)
  observed : Decision

def checkResponse (o : Response) : Bool :=
  match quoteWith base (standard o.scheme) 1784 with
  | .error _ => false
  | .ok r =>
    let read := fun _ : Domain => (o.answer.map Prod.snd).getD (.error .kind)
    decide (dispatch r o.size read = ⟨o.answer.map Prod.fst, o.observed⟩)

abbrev BackupOutput := Result DataFault Unit

def dataPayment (valid : Bool) : Quote :=
  quoteWith (dataIntent 7 (offerPayload 0)) (standard (if valid then 3 else 2)) 1784

def fileNote (openOK : Bool) : Option FileNote := if openOK then some ⟨3,[7]⟩ else none

def outcome (result : DataResult) : BackupOutput :=
  match result with
  | .ok _ => .ok ()
  | .error e => .error e

structure CheckedFile where
  valid : Bool
  openOK : Bool
  file : FileNote
  copy : Option CopyVerdict
  observed : BackupOutput

structure CheckedReader where
  valid : Bool
  openOK : Bool
  read : Result Unit (Option Bytes)
  observed : BackupOutput

def checkFile (o : CheckedFile) :=
  decide (outcome (fromFile (dataPayment o.valid) (fileNote o.openOK) o.file o.copy) = o.observed)

def checkReader (o : CheckedReader) :=
  decide (outcome (fromReader (dataPayment o.valid) (fileNote o.openOK) (fun _ => o.read)) = o.observed)

end Ghost.Funding
