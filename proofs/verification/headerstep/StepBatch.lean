import StepGroup

namespace Ghost.HeaderStep

open Ghost.HeaderParse

def grouped (c : Inputs) (workers : Nat) : Nat → State → List Parsed → Trace
  | 0, s, _ => done s
  | _+1, s, [] => done s
  | fuel+1, s, h :: hs =>
    let jobs := plan c workers s.held (h::hs)
    if shortRun jobs.length then
      proceed s (add c regular s h) (fun next => grouped c workers fuel next hs)
    else
      flush c s (fun next => grouped c workers fuel next ((h::hs).drop jobs.length)) jobs

def batch (c : Inputs) (workers : Nat) (s : State) (hs : List Parsed) :=
  grouped c workers hs.length s hs

def Compatible (c : Inputs) (workers : Nat) (s : State) (hs : List Parsed) :=
  ∀ before tail next results, hs = before ++ tail → Steps c s before next results →
    SharedKey c (plan c workers next.held tail)

variable {c : Inputs} {workers fuel : Nat} {s mid last : State}
  {hs pre tail : List Parsed} {first second : List Added}

theorem join_steps (one : Steps c s pre mid first) (two : Steps c mid tail last second) :
    Steps c s (pre ++ tail) last (first ++ second) := by
  induction one with
  | empty => exact two
  | next ok _ ih => exact .next ok (ih two)

theorem compatible_tail (h : Compatible c workers s hs)
    (eq : hs = pre ++ tail) (done : Steps c s pre mid first) : Compatible c workers mid tail := by
  intro before rest next results split steps
  exact h (pre ++ before) rest next (first ++ results)
    (by rw [eq,split,List.append_assoc]) (join_steps done steps)

theorem fallback {h : Parsed} (small : shortRun (plan c workers s.held (h::hs)).length) :
    grouped c workers (fuel+1) s (h::hs) =
      proceed s (add c regular s h) (fun next => grouped c workers fuel next hs) := by
  rw [grouped,if_pos small]

theorem grouped_serial (enough : hs.length ≤ fuel) (keys : Compatible c workers s hs) :
    grouped c workers fuel s hs = serial c s hs := by
  induction fuel generalizing s hs with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero (by omega : hs.length = 0)
    rw [empty]
    rfl
  | succ n ih =>
    cases hs with
    | nil => rfl
    | cons h hs =>
      let jobs := plan c workers s.held (h::hs)
      by_cases small : shortRun jobs.length
      · rw [fallback small,serial]
        cases step : add c regular s h with
        | error => rfl
        | ok pair =>
          obtain ⟨next,a⟩ := pair
          have more := compatible_tail keys (pre:=[h]) (tail:=hs) rfl (.next step (.empty next))
          exact congrArg (prepend a) (ih (by simpa using enough) more)
      · let tail := (h :: hs).drop jobs.length
        have front : h::hs = jobs.map Job.header ++ tail := (planned_prefix c workers s.held (h::hs)).1
        have fits : tail.length ≤ n := by
          unfold shortRun at small
          simp only [tail,List.length_drop]
          omega
        obtain ⟨seed,ready⟩ := planned c workers s.held (h::hs)
        have shared := keys [] (h::hs) s [] rfl (.empty s)
        have step : grouped c workers (n+1) s (h::hs) =
            flush c s (fun next => grouped c workers n next tail) jobs := by
          rw [grouped,if_neg small]
        rw [step,flush_serial ready shared]
        calc
          _ = segment c s (fun next => serial c next tail) (jobs.map Job.header) :=
            segment_congr (fun _ _ success => ih fits (compatible_tail keys front success))
          _ = serial c s (jobs.map Job.header ++ tail) := segment_serial _ _ _ _
          _ = serial c s (h::hs) := congrArg (serial c s) front.symm

theorem batch_exact (keys : Compatible c workers s hs) :
    batch c workers s hs = serial c s hs := grouped_serial (Nat.le_refl _) keys

theorem batch_prefix (keys : Compatible c workers s hs) :
    Prefix c s hs (batch c workers s hs) := prefix_exact.mp (batch_exact keys).symm

theorem batch_failure {h : Parsed} {why : Fault}
    (keys : Compatible c workers s (pre ++ h :: tail)) (steps : Steps c s pre last first)
    (bad : add c regular last h = .error why) :
    batch c workers s (pre ++ h :: tail) = ⟨last,first,some why⟩ := by
  rw [batch_exact keys,first_failure steps bad]

theorem one_worker (c : Inputs) (s : State) (hs : List Parsed) :
    batch c 1 s hs = serial c s hs := by
  apply batch_exact
  intro before tail next results _ _
  rw [no_group (.inr (by decide : 1 < 2))]
  simp [SharedKey]

#print axioms join_steps
#print axioms compatible_tail
#print axioms fallback
#print axioms grouped_serial
#print axioms batch_exact
#print axioms batch_prefix
#print axioms batch_failure
#print axioms one_worker

end Ghost.HeaderStep
