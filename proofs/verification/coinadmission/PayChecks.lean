import ExtractedPayment

namespace Ghost.CoinAdmission

def Clear (gs : List Gate) := ∀ g ∈ gs, g.error = none
def calls (gs : List Gate) := gs.flatMap (fun g => g.call.toList)

theorem clearIff {gs} : (run gs).error = none ↔ Clear gs := by
  induction gs with
  | nil => simp [run,Clear]
  | cons g gs ih => cases e : g.error <;> simp [run,e,Clear,ih]

theorem passPrefix {gs : List Gate} (clear : Clear gs) (tail : List Gate) :
    run (gs ++ tail) = ⟨(run tail).error,calls gs ++ (run tail).calls⟩ := by
  induction gs with
  | nil => simp [calls]
  | cons g gs ih =>
    have h := clear g List.mem_cons_self
    have rest := ih fun a mem => clear a (List.mem_cons_of_mem _ mem)
    simp [run,h,rest,calls,List.append_assoc]

theorem rejection {gs : List Gate} {err} {trace} :
    run gs = ⟨some err,trace⟩ ↔
      ∃ before g after, gs = before ++ g::after ∧ Clear before ∧ g.error = some err ∧
        trace = calls before ++ g.call.toList := by
  constructor
  · induction gs generalizing trace with
    | nil => simp [run]
    | cons g gs ih =>
      intro hit
      cases e : g.error with
      | some issue =>
        simp [run,e] at hit
        exact ⟨[],g,gs,rfl,by simp [Clear],hit.1 ▸ e,by simpa [calls] using hit.2.symm⟩
      | none =>
        simp [run,e] at hit
        obtain ⟨before,bad,after,rfl,pass,stopped,used⟩ :=
          ih (trace := (run gs).calls) (by rw [← hit.1])
        exact ⟨g::before,bad,after,rfl,by simpa [Clear,e] using pass,stopped,
          by rw [← hit.2,used]; simp [calls]⟩
  · rintro ⟨before,g,after,rfl,clear,hit,rfl⟩
    rw [passPrefix clear]; simp [run,hit]

theorem completeCalls {s : Snapshot} {t : Terms} (ok : (run (approval s t)).error = none) :
    (run (approval s t)).calls = [.opening,.price,.owned,.domain] := by
  have trace := congrArg Result.calls (passPrefix (clearIff.mp ok) [])
  simpa [run,approval,calls] using trace

def Current (s : Snapshot) (t : Terms) :=
  s.now.tip = s.recordTip ∧ t.chain = s.recordChain ∧ ∃ a, s.state = .settled a

def Available (s : Snapshot) (t : Terms) :=
  Current s t ∧ s.opening = some (s.coin.leaf,s.coin.marker) ∧ s.coin.marker ≠ 0 ∧
  s.price = .ok s.fee ∧ s.path ≠ none

def Within (s : Snapshot) (t : Terms) :=
  s.fee ≤ t.limit ∧ s.fee < s.coin.amount ∧ t.recipient ≠ 0 ∧
  (∀ n, t.partialAmount = some n → 0 < n ∧ n < s.coin.amount - s.fee) ∧
  s.coin.number + 1 < 2^64

theorem settledIff (s : Snapshot) (t : Terms) :
    settled s t = none ↔ Current s t := by
  cases h : s.state <;> simp [settled,h,Current] <;> split <;> simp

theorem priceIff (s : Snapshot) : priceError s = none ↔ s.price = .ok s.fee := by
  cases h : s.price <;> simp [priceError,Snapshot.fee,h]

theorem pass (bad : Prop) [Decidable bad] (e : Error) :
    failIf bad e = none ↔ ¬bad := by simp [failIf]

theorem openingIff (s : Snapshot) :
    (if s.opening = none then some .rule else
      failIf (s.opening ≠ some (s.coin.leaf,s.coin.marker)) .wrongKey) = none ↔
    s.opening = some (s.coin.leaf,s.coin.marker) := by
  cases h : s.opening <;> simp [pass]

theorem partialIff (s : Snapshot) (t : Terms) :
    (match t.partialAmount with
    | some n => failIf (¬ (1 ≤ n ∧ n < s.coin.amount - s.fee)) .amount
    | none => none) = none ↔
      ∀ n, t.partialAmount = some n → 0 < n ∧ n < s.coin.amount - s.fee := by
  cases h : t.partialAmount <;> simp [pass] <;> omega

theorem approvalIff (s : Snapshot) (t : Terms) :
    (run (approval s t)).error = none ↔ Available s t ∧ Within s t := by
  simp only [clearIff,Clear,approval,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,settledIff,openingIff,priceIff,pass,Nat.not_le,Nat.not_lt,
    ge_iff_le,gt_iff_lt,Available,Within]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j⟩
    exact ⟨⟨a,b,c,d,j⟩,e,f,g,(partialIff s t).mp h,i⟩
  · rintro ⟨⟨a,b,c,d,j⟩,e,f,g,h,i⟩
    exact ⟨a,b,c,d,e,f,g,(partialIff s t).mpr h,i,j⟩

theorem wrongContext {s : Snapshot} {t : Terms}
    (bad : s.now.tip ≠ s.recordTip ∨ t.chain ≠ s.recordChain) :
    run (approval s t) = ⟨some (.chain .wrongContext),[]⟩ := by
  simp [approval,run,settled,bad]

theorem spentFirst {s : Snapshot} {t : Terms}
    (tip : s.now.tip = s.recordTip) (chain : t.chain = s.recordChain) (used : s.state = .spent) :
    run (approval s t) = ⟨some (.chain .spent),[]⟩ := by
  simp [approval,run,settled,tip,chain,used]

theorem postIff (r : Reply) : post r = none ↔ r.success = true ∧
    r.tag ≠ List.replicate 16 0 ∧ r.nextMarker ≠ List.replicate 32 0 := by
  cases h : r.success <;> simp [post,h,pass,not_or]

#print axioms clearIff
#print axioms passPrefix
#print axioms rejection
#print axioms completeCalls
#print axioms settledIff
#print axioms priceIff
#print axioms pass
#print axioms openingIff
#print axioms partialIff
#print axioms approvalIff
#print axioms wrongContext
#print axioms spentFirst
#print axioms postIff

end Ghost.CoinAdmission
