import TotalPolicyWire

namespace Ghost.TotalWords

open Ghost.Escrow (Slot Request)
open Ghost.CodeProofs.Go

variable {a t : Store} {s : Slot} {rs : List Request} {g : GoEscrowSlot}
  {payload price : List Byte} {out fee : Counter}

theorem routeSlots (h : PolicyHistory a t s rs g payload price out fee) :
    value (held t) = value (held a) + g.remaining ∧
      (book t).outgoing = (book a).outgoing + value fee + value out ∧
      (book t).incoming = (book a).incoming + g.recommitted := by
  obtain ⟨u,run,rfl⟩ := routeLedger h
  obtain ⟨room,exits,deposits,_⟩ :=
    Escrow.balanceSheet (Escrow.opened ((slotStart s).mp h.start) h.fit) run
  rw [(totalsExact t).2.2,(totalsExact a).2.2,← h.link]
  exact ⟨room,exits,deposits⟩

theorem routeBalance (h : PolicyHistory a t s rs g payload price out fee) :
    ∃ before after, hidden a = some before ∧ hidden t = some after ∧
      value after + value (held t) + g.paid + g.actionDebits + g.forfeited + value fee =
      value before + value (held a) := by
  obtain ⟨u,run,rfl⟩ := routeLedger h
  have before := routeCovered h
  have v := Escrow.opened ((slotStart s).mp h.start) h.fit
  obtain ⟨safe,balance⟩ := Escrow.noCreation before v run
  simp only [feeBook] at before balance
  obtain ⟨x,old,ox⟩ := hiddenCovered a (by omega)
  obtain ⟨y,kept,ky⟩ := hiddenCovered t safe
  refine ⟨x,y,old,kept,?_⟩
  rw [(totalsExact t).2.2,(totalsExact a).2.2]
  simp only [fields]
  omega

theorem routeReadback (h : PolicyHistory a t s rs g payload price out fee) :
    ∃ u, Escrow.Trace (Escrow.initial s) rs u ∧
      fields (Escrow.decode (Escrow.encode u)) = g ∧
      (Escrow.encode u).inRange ∧ ¬Escrow.emptyForOpening (Escrow.encode u) := by
  obtain ⟨u,run,rfl⟩ := routeLedger h
  have tr := Escrow.follows run
  have v := Escrow.opened ((slotStart s).mp h.start) h.fit
  have good := Escrow.survives v tr
  exact ⟨u,tr,by rw [Escrow.readBack good],Escrow.withinWords good,Escrow.cannotReopen v tr⟩

theorem routeNonce (h : PolicyHistory a t s rs g payload price out fee)
    (n : Nat) (used : n ∈ Escrow.sequence rs) (e x : Nat) :
    ∃ u, fields u = g ∧ Escrow.Trace (Escrow.initial s) rs u ∧
      ¬Escrow.enabled (Escrow.decode (Escrow.encode u)) (.debit n e x) := by
  obtain ⟨u,run,eq⟩ := routeLedger h
  have tr := Escrow.follows run
  have v := Escrow.opened ((slotStart s).mp h.start) h.fit
  exact ⟨u,eq,tr,Escrow.replayRefused v tr used e x⟩

#print axioms routeSlots
#print axioms routeBalance
#print axioms routeReadback
#print axioms routeNonce

end Ghost.TotalWords
