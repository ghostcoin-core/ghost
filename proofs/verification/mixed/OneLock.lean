import UnifiedUse

namespace Ghost.Mixed
open Spend

/-- Follow one policy lock from its coin charge through its actions. -/
structure Opened (x : Word) (before : Store) (start : State) : Prop where
  marked : Marks (coin x) before [⟨.policy,x⟩] start.markers
  valid : Escrow.Valid start.escrow
  fresh : start.escrow = Escrow.initial start.escrow

variable {x : Word} {s t u : State} {xs ys : List Hit} {rs rest : Ops} {before : Store}

theorem makeLock {template : Escrow.Slot} {wrote after}
    (charge : markSpent before (coin x) = some wrote)
    (kept : used wrote (coin x) ≤ used after (coin x))
    (amount : 0 < template.locked ∧ template.locked < Escrow.amountBound)
    (widths : Escrow.Fits template) :
    Opened x before ⟨after,Escrow.initial template⟩ :=
  ⟨charged charge kept,Escrow.opened amount widths,rfl⟩

theorem lockPresent (start : Opened x before s) : s.markers (coin x) ≠ 0 := by
  obtain ⟨_,h⟩ := start.marked
  exact recordedOccupied h (List.mem_cons_self)

theorem noOtherCharge (start : Opened x before s) (later : History (coin x) s xs rs t) :
    coinWins x xs = 0 ∧ coin x ∉ xs.map Hit.slot := by
  have limit := oneCoin later
  have usedAlready : used s.markers (coin x) = 1 := if_neg (lockPresent start)
  exact ⟨by omega,excluded (both later).1 (lockPresent start)⟩

theorem noPriorCharge {earlier}
    (past : Marks (coin x) earlier ys before) (start : Opened x before s) :
    coin x ∉ ys.map Hit.slot := by
  intro paid
  apply noSecond (append past start.marked) paid
  exact List.mem_cons_self

theorem preciseCounter (start : Opened x before s) (later : History (coin x) s xs rs t) :
    t.escrow.nonce = (Escrow.sequence rs).length ∧
    (Escrow.sequence rs).length < 2^64 ∧ (Escrow.sequence rs).Nodup := by
  have zero := congrArg Escrow.Slot.nonce start.fresh
  change s.escrow.nonce = 0 at zero
  obtain ⟨c,unique⟩ := (markerAndNonce later).2
  have small : t.escrow.nonce < 2^64 := (Escrow.survives start.valid (both later).2).nonce
  exact ⟨by omega,by omega,unique⟩

theorem noReloadReplay (start : Opened x before s) (later : History (coin x) s xs rs t) :
    ¬Escrow.emptyForOpening (Escrow.encode t.escrow) ∧
    ∀ n ∈ Escrow.sequence rs, ∀ expected amount,
      ¬Escrow.enabled (Escrow.decode (Escrow.encode t.escrow)) (.debit n expected amount) := by
  have calls := (both later).2
  exact ⟨Escrow.cannotReopen start.valid calls,
    fun _ seen => Escrow.replayRefused start.valid calls seen⟩

theorem uniqueLock (start : Opened x before s) (later : History (coin x) s xs rs t) :
    coinWins x xs = 0 ∧
    (Escrow.sequence rs).Nodup ∧
    s.escrow.locked = t.escrow.remaining + (rs.map Escrow.Request.payout).sum +
      (rs.map Escrow.Request.returned).sum + (rs.map Escrow.Request.charge).sum +
      t.escrow.forfeited := by
  have calls := (both later).2
  have exactValue := Escrow.completeHistory start.valid calls
  have amount : s.escrow.remaining = s.escrow.locked :=
    congrArg Escrow.Slot.remaining start.fresh
  have clean : s.escrow.forfeited = 0 := congrArg Escrow.Slot.forfeited start.fresh
  rw [amount,clean,Nat.sub_zero] at exactValue
  exact ⟨(noOtherCharge start later).1,(preciseCounter start later).2.2,exactValue⟩

end Ghost.Mixed

#print axioms Ghost.Mixed.makeLock
#print axioms Ghost.Mixed.lockPresent
#print axioms Ghost.Mixed.noOtherCharge
#print axioms Ghost.Mixed.noPriorCharge
#print axioms Ghost.Mixed.preciseCounter
#print axioms Ghost.Mixed.noReloadReplay
#print axioms Ghost.Mixed.uniqueLock
