-- Projected from the selected proof-of-work profile by project.go.
import ChoiceSpec

namespace Ghost.Choice

def nodeChoice (x : Race) : Answer :=
  match x.current, x.candidate with
  | some a, some b =>
    if b == a then
      if x.nextHeight < x.height then {pick := some true}
      else if x.nextHeight == x.height then
        let (old, new) := keep x
        ⟨some (!old && (new || x.draw)), x.retain.isSome, !old && !new⟩
      else {pick := some false}
    else {pick := some (decide (b > a))}
  | _, _ => {pick := none}

end Ghost.Choice
