import CheckPayment

namespace Ghost.Approval

inductive Reply where
  | returned (id : Bytes)
  | lost (seen : Bool)
  deriving DecidableEq

structure Trace where
  submissions : List Bytes
  lookup : Option Bytes
  localId : Option Bytes
  waitForReceipt : Bool
  deriving DecidableEq

def stopped : Trace := ⟨[],none,none,false⟩

def send (b h : Bytes) : Reply → Trace
  | .returned id => ⟨[b],none,some h,id == h⟩
  | .lost found => ⟨[b],some h,some h,found⟩

structure Connection where
  view : Nat
  endpoint : Nat
  entry : Bytes
  amount : Nat
  connector : Nat
  wallet : Nat
  address : Bytes
  deriving DecidableEq

def agrees (r : Intent) (base : Connection) (now : Connection) :=
  base = now ∧ base.entry = r.to ∧ base.amount = r.terms.amount ∧ base.address = r.account

instance (r : Intent) (base now : Connection) : Decidable (agrees r base now) := by
  unfold agrees
  infer_instance

-- In order: the call, before prompting, after the prompt is displayed,
-- after the reply, after checking the bytes, and after the final progress
-- callback. Equality refers to object identities where the page does.
structure Observations where
  start : Connection
  beforePrompt : Connection
  afterPrompt : Connection
  afterReply : Connection
  afterCheck : Connection
  beforeSend : Connection

def samples (t : Observations) := [t.start,t.beforePrompt,t.afterPrompt,t.afterReply,t.afterCheck,t.beforeSend]
def Current (r : Intent) (t : Observations) :=
  ∀ c ∈ samples t, agrees r t.start c

instance (r : Intent) (t : Observations) : Decidable (Current r t) := by
  unfold Current
  infer_instance

-- Trace projects onto network submission, its lookup and the next step.
-- It makes no assertion that a wallet prompt occurred on all failures.
def release (r : Intent) (t : Observations) (v : Verify) (answer : Option Response)
    (reply : Reply) : Trace :=
  if Shape r ∧ Allowed r.terms ∧ Current r t then
    match answer.bind (approve v r) with
    | some (b,h) => send b h reply
    | none => stopped
  else stopped

variable {r : Intent} {t : Observations} {v : Verify} {s : Option Response}
  {reply : Reply} {b h : Bytes}

theorem usesOne (b h : Bytes) (reply : Reply) :
    (send b h reply).submissions = [b] ∧ (send b h reply).localId = some h := by
  cases reply <;> exact ⟨rfl,rfl⟩

theorem atMostOne (r : Intent) (t : Observations) (v : Verify) (s : Option Response)
    (reply : Reply) : (release r t v s reply).submissions.length ≤ 1 := by
  unfold release
  split
  · split
    · rw [(usesOne _ _ _).1]; exact Nat.le_refl _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem permitted (sent : b ∈ (release r t v s reply).submissions) :
    Shape r ∧ Allowed r.terms ∧ Current r t ∧
    ∃ resp h, s = some resp ∧ approve v r resp = some (b,h) ∧
      release r t v s reply = send b h reply := by
  unfold release at sent ⊢
  split
  · rename_i checks
    rw [if_pos checks] at sent
    obtain ⟨shape,ok,live⟩ := checks
    refine ⟨shape,ok,live,?_⟩
    cases s with
    | none => simp [stopped] at sent
    | some resp =>
      rw [Option.bind_some] at sent ⊢
      cases choice : approve v r resp with
      | none => simp [choice,stopped] at sent
      | some pair =>
        obtain ⟨bytes,id⟩ := pair
        simp [choice,(usesOne _ _ _).1] at sent
        subst b
        exact ⟨resp,id,rfl,choice,rfl⟩
  · rename_i no
    simp [stopped,no] at sent

theorem onlySigned (sent : b ∈ (release r t v s reply).submissions) :
    ∃ resp, s = some resp ∧ b = resp.snapshot ∧
      (release r t v s reply).localId = some resp.reported ∧
      v r.chain r.genesis b = some ⟨r.account,expected r,resp.reported⟩ := by
  obtain ⟨_,_,_,resp,id,same,ok,output⟩ := permitted sent
  obtain ⟨_,snapshot,hash,checked⟩ := authentic ok
  rw [hash] at checked output
  exact ⟨resp,same,snapshot,by rw [output,(usesOne _ _ _).2],checked⟩

theorem costBound (sent : b ∈ (release r t v s reply).submissions)
    {c : Checked} (decoded : v r.chain r.genesis b = some c)
    {used unit : Nat} (g : used ≤ c.tx.gasLimit) (p : unit ≤ c.tx.maxPrice) :
    used*unit ≤ 10^16 ∧ c.tx.value + used*unit ≤ r.terms.balance ∧
    c.tx.value + used*unit ≤ r.terms.amount + 10^16 := by
  obtain ⟨_,ok,_,resp,id,_,approved,_⟩ := permitted sent
  have eq := (authentic approved).2.2.2
  rw [decoded] at eq
  cases Option.some.inj eq
  exact totalAtMost ok g p

theorem walletRequired (r : Intent) (t : Observations) (v : Verify) (reply : Reply) :
    release r t v none reply = stopped := by simp [release]

theorem refuseChanged {c : Connection} (seen : c ∈ samples t)
    (changed : c ≠ t.start) : release r t v s reply = stopped := by
  have invalid : ¬Current r t := fun ok => changed (ok c seen).1.symm
  simp [release,invalid]

theorem checkedAtSend (sent : b ∈ (release r t v s reply).submissions) :
    t.beforeSend = t.start ∧ t.beforeSend.address = r.account ∧
      t.beforeSend.amount = r.terms.amount ∧ t.beforeSend.entry = r.to := by
  obtain ⟨eq,to,amt,sender⟩ := (permitted sent).2.2.1 t.beforeSend (by simp [samples])
  rw [←eq]
  exact ⟨rfl,sender,amt,to⟩

theorem lostReply (seen : Bool)
    (sent : b ∈ (release r t v s (.lost seen)).submissions) :
    ∃ h, release r t v s (.lost seen) = ⟨[b],some h,some h,seen⟩ ∧
      v r.chain r.genesis b = some ⟨r.account,expected r,h⟩ := by
  obtain ⟨_,_,_,resp,id,_,ok,output⟩ := permitted sent
  exact ⟨id,output,(authentic ok).2.2.2⟩

theorem inconsistentReply (other : Bytes) (different : other ≠ h) :
    send b h (.returned other) = ⟨[b],none,some h,false⟩ := by
  simp [send,different]

theorem replyIndependent (p q : Reply) :
    (release r t v s p).submissions = (release r t v s q).submissions ∧
    (release r t v s p).localId = (release r t v s q).localId := by
  unfold release
  split
  · split
    · simp only [(usesOne _ _ _).1,(usesOne _ _ _).2,and_self]
    · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

end Ghost.Approval

#print axioms Ghost.Approval.usesOne
#print axioms Ghost.Approval.atMostOne
#print axioms Ghost.Approval.permitted
#print axioms Ghost.Approval.onlySigned
#print axioms Ghost.Approval.costBound
#print axioms Ghost.Approval.walletRequired
#print axioms Ghost.Approval.refuseChanged
#print axioms Ghost.Approval.checkedAtSend
#print axioms Ghost.Approval.lostReply
#print axioms Ghost.Approval.inconsistentReply
#print axioms Ghost.Approval.replyIndependent
