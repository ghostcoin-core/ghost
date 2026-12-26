import CallPaths

namespace Ghost.VMCalls

open Ghost.VMMemory (modulus Ready low lowSmall)

structure Funded (s : Site) : Prop where
  ready : Ready s.mem
  width : s.gas < modulus
  charged : (debit s).status = .enter

def bill (s : Site) := VMMemory.required (effect s.kind) s.args s.env s.mem

def net (s : Site) := bill s - bonus s.kind s.args

variable {s : Site} {x : Child} {r : Returned} {path : Path} {out : Resume} {mem : List UInt8}

theorem costs (paid : Funded s) : (debit s).gas + (debit s).child + bill s = s.gas := by
  have exactCost := (VMMemory.stepReady (member s.kind) paid.ready paid.width
    (a := s.args) (c := s.env) paid.charged).2.2.2
  rw [bill,VMMemory.required,← Nat.add_assoc]
  exact exactCost

theorem stipendCovered (s : Site) :
    100 + bonus s.kind s.args + (if amount s.kind s.args ≠ 0 then 6700 else 0) ≤ bill s := by
  have fixed := (priced s.kind).2.2.2
  unfold bill VMMemory.required VMMemory.surcharge
  rw [fixed]
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  cases k : s.kind <;> simp [bonus,amount,takesValue,effect,VMMemory.additional,
    VMMemory.callExtras,VMMemory.transferCost,stipend] <;>
    by_cases value : s.args 2 = 0 <;> simp [value] <;> omega

theorem grantExact (paid : Funded s) :
    grant s = (debit s).child + bonus s.kind s.args ∧ grant s < modulus := by
  have fee := stipendCovered s
  have fit := paid.width
  have sum := costs paid
  have small : (debit s).child + bonus s.kind s.args < modulus := by omega
  exact ⟨lowSmall small,VMMemory.lowBound _⟩

theorem netCost (paid : Funded s) :
    (debit s).gas + grant s + net s = s.gas ∧ 100 ≤ net s ∧
      (amount s.kind s.args ≠ 0 → 6800 ≤ net s) := by
  have fee := stipendCovered s
  have sum := costs paid
  rw [(grantExact paid).1]
  unfold net
  split at fee <;> omega

theorem successful (x : Child) (ok : x.result = .success) :
    childResult x = ⟨some .success,x.left,x.data⟩ := by simp [childResult,ok]

theorem reverted (x : Child) (err : x.result = .revert) :
    childResult x = ⟨some .revert,x.left,x.data⟩ := by simp [childResult,err,keepRevertGas]

theorem exceptional (x : Child) (err : x.result = .exception) :
    childResult x = ⟨some .exception,0,x.data⟩ := by simp [childResult,err]

theorem restoredGrant (initial : Nat) (x : Child) (why : Early) :
    settleChild initial x (.refused why) = some ⟨none,initial,[]⟩ ∧
    settleChild initial x .missing = some ⟨some .success,initial,[]⟩ ∧
    settleChild initial x .noCode = some ⟨some .success,initial,[]⟩ := ⟨rfl,rfl,rfl⟩

def Bounded (s : Site) (path : Path) (x : Child) : Prop :=
  ∀ frame, path = .entered frame → x.left ≤ grant s

theorem creditBound (child : Bounded s path x) (returned : settleChild (grant s) x path = some r) :
    r.credit ≤ grant s := by
  cases path with
  | stop => contradiction
  | refused | missing | noCode => cases Option.some.inj returned; exact Nat.le_refl _
  | entered frame =>
    cases Option.some.inj returned
    have fit := child frame rfl
    simp only [childResult]
    split <;> omega

theorem parentGas (paid : Funded s) (child : Bounded s path x)
    (returned : settleChild (grant s) x path = some r) (mem : List UInt8) :
    let out := finish s.kind s.args (debit s) mem r
    out.gas = (debit s).gas + r.credit ∧
    out.gas + (grant s - r.credit) + net s = s.gas ∧
    out.gas + 100 ≤ s.gas ∧ out.gas < modulus := by
  have bound := creditBound child returned
  obtain ⟨enough,minFee,_⟩ := netCost paid
  have width := paid.width
  have small : (debit s).gas + r.credit < modulus := by omega
  simp only [finish,lowSmall small]
  refine ⟨trivial,?_,by omega,small⟩
  rw [Nat.add_assoc (debit s).gas,Nat.add_sub_of_le bound,enough]

theorem resumeGas (paid : Funded s) (child : Bounded s path x)
    (next : parentResult s mem path x = some out) : out.gas + 100 ≤ s.gas ∧ out.gas < modulus := by
  obtain ⟨r,returned,rfl⟩ := Option.map_eq_some_iff.mp next
  exact (parentGas paid child returned _).2.2

theorem fullReturn (paid : Funded s) (mem : List UInt8) (why : Early) (x : Child) :
    parentResult s mem (.refused why) x =
      some ⟨s.gas-net s,0,mem,[]⟩ := by
  have sum := (netCost paid).1
  have fit := paid.width
  have small : (debit s).gas + grant s < modulus := by omega
  simp [parentResult,settleChild,finish,lowSmall small]
  omega

theorem noCredit (paid : Funded s) (mem : List UInt8) (frame : Parent) (fault : x.result = .exception) :
    parentResult s mem (.entered frame) x =
      some ⟨(debit s).gas,0,mem,x.data⟩ := by
  have sum := costs paid
  have fit := paid.width
  have small : (debit s).gas < modulus := by omega
  simp [parentResult,settleChild,exceptional x fault,finish,lowSmall small]

end Ghost.VMCalls

#print axioms Ghost.VMCalls.costs
#print axioms Ghost.VMCalls.stipendCovered
#print axioms Ghost.VMCalls.grantExact
#print axioms Ghost.VMCalls.netCost
#print axioms Ghost.VMCalls.successful
#print axioms Ghost.VMCalls.reverted
#print axioms Ghost.VMCalls.exceptional
#print axioms Ghost.VMCalls.restoredGrant
#print axioms Ghost.VMCalls.creditBound
#print axioms Ghost.VMCalls.parentGas
#print axioms Ghost.VMCalls.resumeGas
#print axioms Ghost.VMCalls.fullReturn
#print axioms Ghost.VMCalls.noCredit
