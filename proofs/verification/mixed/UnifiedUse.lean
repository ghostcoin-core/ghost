import MixedSteps

namespace Ghost.Mixed
open Spend

def coinWins (x : Word) (hits : List Hit) :=
  hits.count ⟨.ordinary,x⟩ + hits.count ⟨.policy,x⟩ + hits.count ⟨.bundled,x⟩

def dataWins (x : Word) (hits : List Hit) :=
  hits.count ⟨.release,x⟩ + hits.count ⟨.revoke,x⟩

theorem byRoute (x : Word) (hits : List Hit) :
    (hits.map Hit.slot).count (coin x) = coinWins x hits ∧
    (hits.map Hit.slot).count (data x) = dataWins x hits := by
  have apart : coinAccount ≠ dataAccount := by decide
  unfold coinWins dataWins
  induction hits with
  | nil => simp
  | cons h hits ih =>
    obtain ⟨r,k⟩ := h
    rw [List.map_cons]
    simp only [List.count_cons,ih.1,ih.2]
    cases r <;> by_cases eq : k = x <;>
      simp [Hit.slot,Hit.spend,Spend.slot,account,routeAction,coin,data,
        apart,Ne.symm apart,eq,Ne.symm] <;> omega

variable {x : Word} {p : Slot} {s t u : State} {xs ys : List Hit} {rs rest : Ops}

theorem oneCoin (h : History (coin x) s xs rs t) :
    used s.markers (coin x) + coinWins x xs ≤ 1 := by
  rw [←(byRoute x xs).1]
  exact (markerAndNonce h).1

theorem oneData (h : History (data x) s xs rs t) :
    used s.markers (data x) + dataWins x xs ≤ 1 := by
  rw [←(byRoute x xs).2]
  exact (markerAndNonce h).1

theorem oneEach (a : History (coin x) s xs rs t) (b : History (data x) s xs rs t) :
    coinWins x xs ≤ 1 ∧ dataWins x xs ≤ 1 ∧ (Escrow.sequence rs).Nodup := by
  have coinLimit := oneCoin a
  have dataLimit := oneData b
  exact ⟨by omega,by omega,(markerAndNonce a).2.2⟩

theorem laterBlocked (a : History p s xs rs t) (b : History p t ys rest u)
    (win : p ∈ xs.map Hit.slot) : p ∉ ys.map Hit.slot :=
  excluded (both b).1 (occupied a win)

theorem cannotReplay {n} (a : History p s xs rs t) (b : History p t ys rest u)
    (paid : n ∈ Escrow.sequence rs) :
    n ∉ Escrow.sequence rest ∧ ∀ expected debit, ¬Escrow.enabled u.escrow (.debit n expected debit) := by
  have before := (Escrow.nonceRange (both a).2 paid).2
  have after := (markerAndNonce b).2.1
  constructor
  · exact fun q => Nat.not_le_of_gt before (Escrow.nonceRange (both b).2 q).1
  · intro expected debit ok
    have eq := (Escrow.staleDebit ok).1
    omega

theorem failedAction {arg : Escrow.Action} {called : Escrow.Slot}
    (ok : Escrow.Checked s.escrow arg)
    (start : t.escrow = Escrow.keep s.escrow arg called .reverted)
    (later : History p t ys rest u) :
    arg.nonce ∉ Escrow.sequence rest ∧ arg.nonce < u.escrow.nonce := by
  have count := (markerAndNonce later).2.1
  have eq : t.escrow.nonce = s.escrow.nonce + 1 := by
    rw [start]
    exact (Escrow.effects ok.affordable).nonce
  have checked : arg.nonce = s.escrow.nonce := (Escrow.staleDebit ok.affordable).1
  constructor
  · intro used
    have lower := (Escrow.nonceRange (both later).2 used).1
    omega
  · omega

end Ghost.Mixed

#print axioms Ghost.Mixed.byRoute
#print axioms Ghost.Mixed.oneCoin
#print axioms Ghost.Mixed.oneData
#print axioms Ghost.Mixed.oneEach
#print axioms Ghost.Mixed.laterBlocked
#print axioms Ghost.Mixed.cannotReplay
#print axioms Ghost.Mixed.failedAction
