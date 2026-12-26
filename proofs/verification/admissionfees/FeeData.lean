import FeeAdapter
import AdmissionWire

namespace Ghost.AdmissionFees
open DataAdmission RevealEncoding

def dataAt (p : Profile) (s : Snapshot) : Snapshot := {s with now := atPrice p s.now}

variable {p q : Profile} {s u : Snapshot} {t : Terms} {x : Data}

-- A native check can never return a different amount. This discharges
-- the separate equality in the submission gate, even on a previous fee.
theorem dataReturns (p : Profile) (a b : Amount) :
    check p .data a.val = .ok b ↔ b = a ∧ Live p .data (HeaderParse.integer a.val) := by
  rw [checkIff a.property,Subtype.ext_iff]
  rfl

theorem dataLaunch (p : Profile) (s : Snapshot) (t : Terms) :
    (run (release (dataAt p s) t)).reason = none ↔
      Current s ∧ s.owns = true ∧ Live p .data (HeaderParse.integer t.fee.val) := by
  rw [releaseIff]
  have checked : Quoted (dataAt p s) t ↔ Live p .data (HeaderParse.integer t.fee.val) :=
    numericCheck p .data _ t.fee.property
  rw [checked]
  constructor
  · rintro ⟨a,_,b,c⟩
    exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨a,⟨(maximumWord c).1,(maximumWord c).2.1⟩,b,c⟩

theorem dataSubmission (seen : x = handoff (dataAt p s) (dataAt q u) t) (w : Widths s t)
    (digest : Bytes → Bytes) (proof bytes : Bytes) (ticket : Pending) :
    x.tracked digest proof = .ok (bytes,ticket) ↔
      Current u ∧ SameRecord s u ∧ Live q .data (HeaderParse.integer t.fee.val) ∧
      proof.length ≤ 1638400 ∧ bytes = x.packet proof ∧ ticket.network = u.now.tip.network ∧
      ticket.hash = digest bytes := by
  rw [submissionIff seen w]
  have yes : (dataAt q u).now.quote .data t.fee.val = .ok t.fee ↔
      Live q .data (HeaderParse.integer t.fee.val) := by
    exact (dataReturns q t.fee t.fee).trans (and_iff_right rfl)
  rw [yes]
  rfl

theorem sameData (seen : x = handoff (dataAt p s) (dataAt p s) t) (w : Widths s t)
    (launch : (run (release (dataAt p s) t)).reason = none)
    (digest : Bytes → Bytes) (proof bytes : Bytes) (ticket : Pending) :
    x.tracked digest proof = .ok (bytes,ticket) ↔
      proof.length ≤ 1638400 ∧ bytes = x.packet proof ∧ ticket.network = s.now.tip.network ∧
      ticket.hash = digest bytes := by
  rw [dataSubmission seen w]
  obtain ⟨current,_,live⟩ := (dataLaunch ..).mp launch
  simp [current,live,SameRecord]

-- The caller may have obtained a fresh quote before the release call.
-- Its amount must pass the actual price gates at both later tips.
theorem dataRepricing {offered made now : Tail}
    (initial : quote .data (profile offered) none = .fee (HeaderParse.integer t.fee.val))
    (seen : x = handoff (dataAt (profile made) s) (dataAt (profile now) u) t) (w : Widths s t)
    (digest : Bytes → Bytes) (proof bytes : Bytes) (ticket : Pending) :
    ((run (release (dataAt (profile made) s) t)).reason = none ∧
      x.tracked digest proof = .ok (bytes,ticket)) ↔
      (Current s ∧ s.owns = true ∧ Repriced (profile offered) (profile made) .data) ∧
      Current u ∧ SameRecord s u ∧ Repriced (profile offered) (profile now) .data ∧
      proof.length ≤ 1638400 ∧ bytes = x.packet proof ∧ ticket.network = u.now.tip.network ∧
      ticket.hash = digest bytes := by
  rw [dataLaunch,dataSubmission seen w,repriceIff initial,repriceIff initial]

theorem rawData {made now : Tail}
    (launch : (run (release (dataAt (profile made) s) t)).reason = none)
    (seen : x = handoff (dataAt (profile made) s) (dataAt (profile now) u) t) (w : Widths s t)
    {digest : Bytes → Bytes} {proof bytes : Bytes} {ticket : Pending}
    (sent : x.tracked digest proof = .ok (bytes,ticket)) :
    let paid := HeaderParse.integer ((bytes.drop 159).take 32)
    paid = HeaderParse.integer t.fee.val ∧ 0 < paid ∧ paid ≤ 250000000000000000 ∧
    Accounted (profile now) .data paid ∧
    Quote.units .data * (profile made).beta ≤ paid ∧ Quote.units .data * (profile now).beta ≤ paid := by
  have old := (maximumWord ((dataLaunch ..).mp launch).2.2)
  obtain ⟨_,_,live,_,packet,_⟩ := (dataSubmission seen w _ _ _ _).mp sent
  have slices := packetFields seen w proof
  rw [← packet] at slices
  simp only [widths,List.cons_append,List.nil_append,splitBytes,
    List.drop_drop,List.cons.injEq] at slices
  obtain ⟨_,_,_,_,_,_,_,_,fee,_⟩ := slices
  dsimp only
  rw [fee,(feeBytes t.fee).2.2.1]
  exact ⟨rfl,old.1,old.2.1,accounted live,old.2.2.2,(maximumWord live).2.2.2⟩

#print axioms dataReturns
#print axioms dataLaunch
#print axioms dataSubmission
#print axioms sameData
#print axioms dataRepricing
#print axioms rawData

end Ghost.AdmissionFees
