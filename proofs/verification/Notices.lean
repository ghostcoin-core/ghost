import CallHistory

namespace Ghost.Opening
open Journal

-- Deposit notices have no spent-marker topic. Each ordinary reveal
-- contributes exactly one, under the marker account for that kind.
def Notice.slot : Notice → Option Spend.Slot
  | .deposit .. => none
  | .payment change _ _ => some (Spend.coinAccount,change.marker)
  | .decision _ _ marker => some (Spend.dataAccount,marker)

def charges (f : Frame Notice) (cs : List Call) :=
  (notices f cs).filterMap (fun n => n.2.slot)

theorem noticeSlot (c : Call) :
    c.notice.slot = c.request.use.map (fun u => u.win.slot) := by
  unfold Call.notice
  cases c.request with
  | deposit => rfl
  | spend u =>
    cases u with
    | mk action packet trace => cases action <;> rfl

theorem oneCharge (f : Frame Notice) (cs : List Call) :
    charges f cs = ((receipts f cs).2.map Use.win).map Spend.Spend.slot := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    unfold charges at *
    simp only [notices, receipts, Call.winner]
    cases flag : (c.execute f).2 <;> cases which : c.request.use <;>
      simp only [Bool.false_eq_true, if_false, ite_true, Option.toList_some,Option.toList_none,
        List.filterMap_cons, List.cons_append, List.nil_append, List.map_cons,noticeSlot,which,
        Option.map_none, Option.map_some,ih]

theorem chargeLimit {K w cs} (ok : CallsChecked K w cs) (f : Frame Notice)
    (p : Spend.Slot) : (charges f cs).count p ≤ 1 := by
  have h := Spend.recordedOnce (recorded (checkedStable cs p (f.markers w)))
  rw [checkedReplay ok] at h
  rw [oneCharge]
  exact Nat.le_trans (Nat.le_add_left _ _) h

theorem receiptAgreement {K w cs} (ok : CallsChecked K w cs) (f : Frame Notice)
    {p} (seen : w.raw p) :
    (receipts f cs).1.view.get (.storage p) ≠ 0 ↔
      f.view.get (.storage p) ≠ 0 ∨ p ∈ charges f cs := by
  rw [usedExactly ok f seen,oneCharge]
  simp

abbrev Item := Spend.Word × Notice

theorem sameTopic {ns : List Item} {p} {x y : Item}
    (unique : (ns.filterMap (fun n => n.2.slot)).count p ≤ 1)
    (one : x ∈ ns) (two : y ∈ ns) (xp : x.2.slot = some p) (yp : y.2.slot = some p) :
    x = y := by
  induction ns with
  | nil => contradiction
  | cons n ns ih =>
    by_cases eq : n.2.slot = some p
    · have empty : p ∉ ns.filterMap (fun n => n.2.slot) := by
        intro found
        have pos := List.count_pos_iff.mpr found
        simp only [List.filterMap_cons,eq,List.count_cons_self] at unique
        omega
      have first : ∀ z : Item, z ∈ n::ns → z.2.slot = some p → z = n := by
        intro z hz key
        rcases List.mem_cons.mp hz with a|b
        · exact a
        · exact False.elim (empty (List.mem_filterMap.mpr ⟨z,b,key⟩))
      exact (first x one xp).trans (first y two yp).symm
    · have rest : ∀ z : Item, z ∈ n::ns → z.2.slot = some p → z ∈ ns := by
        intro z hz key
        rcases List.mem_cons.mp hz with a|b
        · exact False.elim (eq (a ▸ key))
        · exact b
      apply ih _ (rest x one xp) (rest y two yp)
      cases h : n.2.slot with
      | none => simpa [List.filterMap_cons,h] using unique
      | some v =>
        have ne : v ≠ p := by intro same; apply eq; rw [h,same]
        simpa only [List.filterMap_cons,h,List.count_cons_of_ne ne] using unique

theorem decisionUnique {K w cs} (ok : CallsChecked K w cs) (f : Frame Notice)
    {t z p q x y m}
    (a : (t,Notice.decision p x m) ∈ notices f cs)
    (b : (z,Notice.decision q y m) ∈ notices f cs) :
    t = z ∧ p = q ∧ x = y := by
  have same := sameTopic (chargeLimit ok f (Spend.dataAccount,m)) a b rfl rfl
  simpa using same

theorem noSecondPurpose {K w cs} (ok : CallsChecked K w cs) (f : Frame Notice)
    {tx party marker}
    (revoked : (tx,Notice.decision nodeRevoke party marker) ∈ notices f cs) :
    ¬∃ other recipient, (other,Notice.decision nodeRelease recipient marker) ∈ notices f cs := by
  rintro ⟨other,recipient,release⟩
  exact (by decide : nodeRevoke ≠ nodeRelease) (decisionUnique ok f revoked release).2.1

theorem noticeOrigin {tx log cs f} (has : (tx,log) ∈ notices f cs)
    (spend : log.slot ≠ none) :
    ∃ u ∈ (receipts f cs).2, ∃ place, log = Request.notice place (.spend u) := by
  induction cs generalizing f with
  | nil => contradiction
  | cons c cs ih =>
    simp only [notices] at has
    simp only [receipts,List.mem_append]
    cases h : (c.execute f).2
    · rw [h] at has
      obtain ⟨u,mem,rest⟩ := ih has
      exact ⟨u,.inr mem,rest⟩
    · simp only [h,ite_true] at has
      rcases List.mem_cons.mp has with head|tail
      · have eq := congrArg Prod.snd head
        change log = c.notice at eq
        cases item : c.request with
        | deposit k leaf =>
          have empty : log.slot = none := by rw [eq,Call.notice,item]; rfl
          exact False.elim (spend empty)
        | spend u =>
          refine ⟨u,.inl ?_,c.position,?_⟩
          · simp [Call.winner,h,item,Request.use]
          · rw [eq,Call.notice,item]
      · obtain ⟨u,mem,rest⟩ := ih tail
        exact ⟨u,.inr mem,rest⟩

theorem noticeFor {u f cs} (win : u ∈ (receipts f cs).2) :
    ∃ tx place, (tx,Request.notice place (.spend u)) ∈ notices f cs := by
  induction cs generalizing f with
  | nil => contradiction
  | cons c cs ih =>
    simp only [receipts,List.mem_append] at win
    simp only [notices]
    rcases win with first|later
    · cases h : (c.execute f).2
      · simp [Call.winner,h] at first
      · cases item : c.request with
        | deposit => simp [Call.winner,h,item,Request.use] at first
        | spend v =>
          have eq : u = v := by simpa [Call.winner,h,item,Request.use] using first
          exact ⟨c.tx,c.position,by simp [Call.notice,item,eq]⟩
    · obtain ⟨t,p,mem⟩ := ih later
      exact ⟨t,p,by split <;> simp [mem]⟩

theorem paymentNotice {K w cs f tx change recipient amount} (ok : CallsChecked K w cs)
    (held : (tx,Notice.payment change recipient amount) ∈ notices f cs) :
    ∃ u ∈ (receipts f cs).2, Verified K u ∧ u.kind = .coinV2 ∧
      change = record u change.place ∧ recipient = u.packet.recipient ∧
      amount = u.packet.out ∧ (u.input.slot K).2 = change.marker := by
  obtain ⟨u,win,p,eq⟩ := noticeOrigin held (by intro h; cases h)
  have proof := verifiedWin (checkedSound ok) (s := f.markers w)
    (u := u) (by rw [checkedReplay ok]; exact win)
  cases h : u.kind <;> simp only [Request.notice,h,Notice.payment.injEq] at eq
  · obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨u,win,proof,h,rfl,rfl,rfl,(congrArg Prod.snd (charged proof)).symm⟩
  · contradiction

theorem decisionNotice {K w cs f tx p party marker} (ok : CallsChecked K w cs)
    (held : (tx,Notice.decision p party marker) ∈ notices f cs) :
    ∃ u ∈ (receipts f cs).2, Verified K u ∧
      ((p = nodeRelease ∧ u.action = .release) ∨ (p = nodeRevoke ∧ u.action = .revoke)) ∧
      readBE (published (u.packet.publicAt dataRoute) 123) 20 = party ∧
      (u.input.slot K).2 = marker := by
  obtain ⟨u,win,loc,eq⟩ := noticeOrigin held (by intro h; cases h)
  have proof := verifiedWin (checkedSound ok) (s := f.markers w)
    (u := u) (by rw [checkedReplay ok]; exact win)
  cases h : u.kind <;> simp only [Request.notice,h,Notice.decision.injEq] at eq
  · contradiction
  · obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨u,win,proof,purposeMeans proof h,readField _ dataRecipientRoute,
      (congrArg Prod.snd (charged proof)).symm⟩

end Ghost.Opening
#print axioms Ghost.Opening.noticeSlot
#print axioms Ghost.Opening.oneCharge
#print axioms Ghost.Opening.chargeLimit
#print axioms Ghost.Opening.receiptAgreement
#print axioms Ghost.Opening.sameTopic
#print axioms Ghost.Opening.decisionUnique
#print axioms Ghost.Opening.noSecondPurpose
#print axioms Ghost.Opening.noticeOrigin
#print axioms Ghost.Opening.noticeFor
#print axioms Ghost.Opening.paymentNotice
#print axioms Ghost.Opening.decisionNotice
