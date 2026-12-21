import Notices
import Outcomes

namespace Ghost.Opening
open Journal

namespace Samples

-- A trace in which the only metadata key observed here is the total
-- counter, separate from both marker accounts.
def watched : Watch where
  raw p := decide (p.1 = Spend.coinAccount ∨ p.1 = Spend.dataAccount)
  accounts _ h := of_decide_eq_true h

def initialFrame : Frame Notice := ⟨⟨fun _ => 0, fun _ => [], 0⟩,[]⟩

def request (u : Use) (tx : Spend.Word) (fail discard : Bool) : Call :=
  ⟨.spend u,tx,⟨0,1⟩,fun _ => [],fun op => fail && op == .debitTotal,true,!discard⟩

theorem checks {K u} (proof : Verified K u) (tx : Spend.Word) (fail discard : Bool) :
    Call.Checked K watched (request u tx fail discard) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p eq
    have k : u.win.slot = p := Option.some.inj eq
    rw [←k]
    obtain ⟨action,packet,trace⟩ := u
    cases action <;> rfl
  · simp [Call.set,request]
  · intro x eq _
    exact Request.spend.inj eq ▸ proof

def attempts (u v : Use) :=
  [request u 1 true false,request u 2 false true,
   request v 3 false false,request u 4 false false]

theorem validCalls {K u v} (one : Verified K u) (two : Verified K v) :
    CallsChecked K watched (attempts u v) := by
  intro c h
  simp only [attempts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact checks one _ _ _
  · exact checks one _ _ _
  · exact checks two _ _ _
  · exact checks one _ _ _

theorem trialEntry (u : Use) :
    (request u 1 true false).entry = .refused u ∧
    (request u 2 false true).entry = .reverted u ∧
    (request u 3 false false).entry = .attempt u ∧
    (request u 4 false false).entry = .attempt u := by
  cases h : u.kind <;>
    simp only [Call.entry,request,Call.ok,Request.program,h,Call.set] <;>
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem realTrial {K u v} (a : Verified K u) (b : Verified K v)
    (equal : u.input = v.input) (nz : v.win.slot.2 ≠ 0) :
    let result := receipts initialFrame (attempts u v)
    result.2 = [v] ∧ result.1.view.get (.storage v.win.slot) ≠ 0 ∧
    (Opening.charges initialFrame (attempts u v)) = [v.win.slot] := by
  have ok := validCalls a b
  have trace := congrArg Prod.snd (checkedReplay ok initialFrame)
  simp only [attempts,List.map_cons,List.map_nil,(trialEntry u).1,(trialEntry u).2.1,
    (trialEntry v).2.2.1,(trialEntry u).2.2.2] at trace
  have win : (receipts initialFrame (attempts u v)).2 = [v] := by
    unfold attempts
    rw [←trace]
    have free : initialFrame.markers watched v.win.slot = 0 := by
      simp [Frame.markers,initialFrame]
    simp only [replay, Entry.apply,Option.toList_none,List.nil_append]
    simpa only [replay, Entry.apply] using acceptsOnce (sameSlot b a equal.symm) free nz
  have seen := (checks b 3 false false).1.1 v.win.slot rfl
  refine ⟨win,?_,?_⟩
  · rw [usedExactly ok initialFrame seen]
    exact .inr ⟨v,by rw [win]; exact List.mem_cons_self,rfl⟩
  · rw [oneCharge,win]
    rfl

theorem ordinaryRetries :
    (receipts initialFrame (attempts (pay 0) (pay 2))).2 = [pay 2] ∧
    (receipts initialFrame (attempts (pay 2) (pay 0))).2 = [pay 0] ∧
    (receipts initialFrame (attempts (act true) (act false))).2 = [act false] ∧
    (receipts initialFrame (attempts (act false) (act true))).2 = [act true] := by
  obtain ⟨_,coins,items⟩ := allReachable
  exact ⟨(realTrial (coins 0) (coins 2) alternatives.2.1 (by decide +kernel)).1,
    (realTrial (coins 2) (coins 0) alternatives.2.1.symm (by decide +kernel)).1,
    (realTrial (items true) (items false) alternatives.2.2 (by decide +kernel)).1,
    (realTrial (items false) (items true) alternatives.2.2.symm (by decide +kernel)).1⟩

theorem receiptTrial {K u v} (a : Verified K u) (b : Verified K v)
    (same : u.input = v.input) (nz : v.win.slot.2 ≠ 0) :
    notices initialFrame (attempts u v) = [(3,Request.notice ⟨0,1⟩ (.spend v))] := by
  have win := (realTrial a b same nz).1
  have one : (request u 1 true false).succeeds initialFrame = false := by
    cases h : u.kind <;>
      simp [Call.succeeds,Call.ok,request,Call.set,WriteSet.effects,Request.program,h,complete,stops,coinSpend,dataSpend]
  have two : (request u 2 false true).succeeds initialFrame = false := by
    simp [Call.succeeds,request]
  have failed := (callOutcome _ _).trans one
  have dropped := (callOutcome _ _).trans two
  have charged : (request v 3 false false).succeeds initialFrame = true := by
    cases h : v.kind <;>
      simp [Call.succeeds,Call.ok,request,Call.set,WriteSet.effects,Request.program,h,complete,stops,
        coinSpend,dataSpend,Request.free,initialFrame] <;> exact nz
  have spent := (callOutcome _ _).trans charged
  generalize final : ((request v 3 false false).execute initialFrame).1 = finish at *
  have last : ((request u 4 false false).execute finish).2 = false := by
    cases choice : ((request u 4 false false).execute finish).2
    · rfl
    · simp only [attempts,receipts,Call.winner,failed,dropped,failedCall failed,failedCall dropped,
          spent,final,choice,Bool.false_eq_true,if_false,ite_true,Option.toList_none,
          List.nil_append] at win
      have count := congrArg List.length win
      simp [request,Request.use] at count
  simp only [attempts,notices,failed,dropped,failedCall failed,failedCall dropped,
    spent,final,last,Bool.false_eq_true,if_false,ite_true]
  rfl

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.checks
#print axioms Ghost.Opening.Samples.validCalls
#print axioms Ghost.Opening.Samples.trialEntry
#print axioms Ghost.Opening.Samples.realTrial
#print axioms Ghost.Opening.Samples.ordinaryRetries
#print axioms Ghost.Opening.Samples.receiptTrial
