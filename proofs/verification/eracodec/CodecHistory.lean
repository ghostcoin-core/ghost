import CodecCursor

namespace Ghost.EraCodec

-- Callers may skip, partially consume, or exhaust any combination of
-- readers in between calls. Even the resulting decoder state is arbitrary.
structure Call where
  page : Page
  consume : Streams Decoder → Streams Decoder

def run (typed : Bool) (old : Option (Streams Decoder)) (n : Nat) : List Call → List Output
  | [] => []
  | c::cs =>
    let s := step typed old n (arrive c.page n)
    observe s :: run typed (s.value.map c.consume) s.next cs

def reference (n : Nat) : List Call → List Output
  | [] => []
  | c::cs =>
    let expected := original n (referenceArrival c.page n)
    expected :: reference expected.next cs

theorem sameTrace (typed : Bool) (old : Option (Streams Decoder)) (n : Nat) (cs : List Call) :
    run typed old n cs = reference n cs := by
  induction cs generalizing n old with
  | nil => rfl
  | cons c cs ih =>
    rw [run, reference, ih]
    have call := sameCall typed old n c.page
    have count := congrArg Output.next call
    rw [call, ←count]
    rfl

theorem initial (start : Nat) (cs : List Call) :
    run true none start cs = run false none start cs := by rw [sameTrace,sameTrace]

-- Only a ready record changes the next index. Error and exhaustion
-- transitions clear all three readers, including any partial result.
def progress : Event → Nat
  | .ready _ => 1
  | _ => 0

theorem stepPosition (typed : Bool) (old : Option (Streams Decoder)) (n : Nat)
    (bounded : n < 2^64) (event : Event) :
    (step typed old n event).next = (n + progress event) % modulus := by
  cases event with
  | ready => rfl
  | _ => exact (Nat.mod_eq_of_lt bounded).symm

theorem available (typed : Bool) (old : Option (Streams Decoder)) (n : Nat) (event : Event) :
    (step typed old n event).value.isSome = true ↔ ∃ s, event = .ready s := by
  cases event <;> simp [step]

theorem retry (typed : Bool) (old : Option (Streams Decoder)) (n : Nat) (e : Fault)
    (s : Streams Nat) :
    let failed := step typed old n (.fieldError e)
    step typed failed.value failed.next (.ready s) = step typed none n (.ready s) := rfl

theorem retryIndex (typed : Bool) (old : Option (Streams Decoder)) (n : Nat) (e : Fault)
    (s : Streams Nat) :
    let failed := step typed old n (.indexError e)
    step typed failed.value failed.next (.ready s) = step typed none n (.ready s) := rfl

#print axioms sameTrace
#print axioms initial
#print axioms stepPosition
#print axioms available
#print axioms retry
#print axioms retryIndex

end Ghost.EraCodec
