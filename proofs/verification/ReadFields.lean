import StatementHeaders

namespace Ghost.Frame

abbrev Octets := List Nat
abbrev Parts := List Octets

theorem shortCode {a b : Intent} {s t : Octets}
    (same : header a ++ s = header b ++ t) (le : (header a).length ≤ (header b).length) : a = b := by
  have h := congrArg (List.take (header a).length) same
  rw [List.take_left,List.take_append_of_le_length le] at h
  exact distinctCodes a b le h

theorem decodeCode {a b : Intent} {s t : Octets}
    (same : header a ++ s = header b ++ t) : a = b ∧ s = t := by
  have eq : a = b := by
    rcases Nat.le_total (header a).length (header b).length with left | right
    · exact shortCode same left
    · exact (shortCode same.symm right).symm
  subst b
  exact ⟨rfl,List.append_cancel_left same⟩

theorem decodeTag {a b : Intent} {s t : Octets}
    (same : frameTag a ++ s = frameTag b ++ t) : frameTag a = frameTag b ∧ s = t := by
  have first (q : Intent) (x : Octets) : (frameTag q ++ x).headD 0 = (frameTag q).headD 0 := by
    cases q <;> rfl
  have lead := congrArg (fun l => l.headD 0) same
  change (frameTag a ++ s).headD 0 = (frameTag b ++ t).headD 0 at lead
  rw [first,first] at lead
  exact List.append_inj same (by rw [(checkedLayouts a).2.1, (checkedLayouts b).2.1, lead])

theorem decodeFields {xs ys : Parts}
    (lens : xs.map List.length = ys.map List.length)
    (contents : xs.flatten = ys.flatten) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at lens
      simp only [List.flatten_cons] at contents
      obtain ⟨eq,tail⟩ := List.append_inj contents lens.1
      rw [eq,ih lens.2 tail]

end Ghost.Frame

#print axioms Ghost.Frame.shortCode
#print axioms Ghost.Frame.decodeCode
#print axioms Ghost.Frame.decodeTag
#print axioms Ghost.Frame.decodeFields
