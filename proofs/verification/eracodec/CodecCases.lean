import CodecRows

namespace Ghost.EraCodec

-- Stage zero is the index read. Stages one through four request the
-- sections, in order. The final case has no injected file error.
def fixture (sample : Sample) (stage : Nat) : Page where
  start := initialNumber
  count := 2
  index := fun _ => if stage = 0 then .error (.other 1) else .ok sample.first
  read := fun tag _ =>
    if stage+2 = tag then .failed (.other 1)
    else .found tag (sample.sizes[tag-3]?.getD 0)

def accesses (p : Page) (s : Sample) (n : Nat) : List Int :=
  if exhausted p.start p.count n then []
  else s.index :: (match p.index n with
    | .error _ => []
    | .ok off => (scan p.read off fields).trace.map Prod.snd)

def predict (typed : Bool) (old : Option (Streams Decoder)) (n : Nat) :
    List (Sample × Nat) → List Mark
  | [] => []
  | (sample,stage)::rest =>
    let p := fixture sample stage
    let st := step typed old n (arrive p n)
    let kept := if st.value.isSome then 3 - created typed old else 0
    let row : Mark := ⟨st.more, st.next, number st.next, (reported st.error).isSome,
                        st.value.isSome, kept, accesses p sample n⟩
    row :: predict typed st.value st.next rest

def scenario (stage : Nat) : List (Sample × Nat) :=
  [(firstSample,5)] ++
  (if stage < 5 then [(secondSample,stage)] else []) ++
  [(secondSample,5),(secondSample,5)]

def matchesTrial (t : Trial) :=
  decide (predict t.typed none initialNumber (scenario t.failAt) = t.marks)

theorem exercised : trials.map Trial.failAt = List.range 6 ++ List.range 6 ∧
    trials.map Trial.typed = List.replicate 6 false ++ List.replicate 6 true ∧
    (trials.map (fun t => t.marks.length)).sum = 46 := by decide

set_option maxHeartbeats 1200000 in
theorem compiledReads : trials.all matchesTrial = true := by decide

#print axioms exercised
#print axioms compiledReads

end Ghost.EraCodec
