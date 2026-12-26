import TreeRetention

namespace Ghost.CanonicalTrees

structure Later where
  digest : Option Nat
  markers : List Nat
  deriving DecidableEq

-- Results of the two witness verifiers for this marker and snapshot root.
structure Witness where
  member : Option (Nat × Option Nat)
  absent : Bool

inductive Status where
  | unspent
  | snapshot (position : Nat) (appended : Option Nat)
  | later (height : Nat)
  deriving DecidableEq

structure Checked where
  network : Nat × Nat
  marker : Nat
  snapshot : Nat
  tip : Nat
  hash : Nat
  status : Status
  deriving DecidableEq

inductive KeepError where
  | missing (height : Nat)
  | roots (height : Nat)
  | count (expected got : Nat)
  | digest (height : Nat)
  | witness
  deriving DecidableEq

inductive Reply where
  | ok (value : Checked)
  | bad (error : KeepError)
  deriving DecidableEq

def validate (q : Proof) (h : Nat) : List Later → Option KeepError
  | [] => none
  | b::bs =>
    match q.rootsAt h with
    | none => some (.roots h)
    | some roots =>
      if b.digest ≠ some roots.digest then some (.digest h)
      else validate q (h+1) bs

def keepGate (q : Proof) (height : Nat) (blocks : List Later) : Option KeepError :=
  if !(q.headerAt height) then some (.missing height)
  else if (q.rootsAt height).isNone then some (.roots height)
  else if missingList blocks.length (q.tip-height) then some (.count (q.tip-height) blocks.length)
  else validate q (afterSnapshot height) blocks

def inspect (m h : Nat) : List Later → Status
  | [] => .unspent
  | b::bs => if m ∈ b.markers then .later h else inspect m (h+1) bs

def status (proof : Witness) (m h : Nat) (blocks : List Later) : Option Status :=
  match proof.member with
  | some (pos,appended) => some (.snapshot pos appended)
  | none => if proof.absent then some (inspect m (afterSnapshot h) blocks) else none

def stamp (q : Proof) (m h : Nat) (st : Status) : Checked :=
  ⟨q.network,m,h,q.tip,q.tipHash,st⟩

def keepUp (m : Nat) (q : Proof) (h : Nat) (w : Witness) (blocks : List Later) : Reply :=
  match keepGate q h blocks with
  | some e => .bad e
  | none =>
    match status w m h blocks with
    | none => .bad .witness
    | some st => .ok (stamp q m h st)

def holds (prior : Checked) (q : Proof) : Bool :=
  q.network == prior.network && q.tipHash == prior.hash && q.tip == prior.tip

def statusFor (prior : Checked) (marker : Nat) (q : Proof) :=
  if prior.marker == marker && holds prior q then some prior.status else none

variable {q : Proof} {blocks : List Later} {h m : Nat}

theorem allDigests : validate q h blocks = none ↔
    ∀ (i : Nat) (b : Later), blocks[i]? = some b →
      ∃ r, q.rootsAt (h+i) = some r ∧ b.digest = some r.digest := by
  induction blocks generalizing h with
  | nil => simp [validate]
  | cons first rest ih =>
    have step : validate q h (first::rest) = none ↔
        (∃ r, q.rootsAt h = some r ∧ first.digest = some r.digest) ∧ validate q (h+1) rest = none := by
      cases e : q.rootsAt h with
      | none => simp [validate,e]
      | some r => by_cases dig : first.digest = some r.digest <;> simp [validate,e,dig]
    rw [step,ih]
    constructor
    · rintro ⟨top,tail⟩ i b atIndex
      cases i with
      | zero => simp at atIndex; subst b; exact top
      | succ j =>
        rw [List.getElem?_cons_succ] at atIndex
        rw [show h+(j+1) = h+1+j by omega]
        exact tail _ _ atIndex
    intro all
    refine ⟨all 0 first rfl,?_⟩
    intro i b got
    rw [show h+1+i = h+(i+1) by omega]
    exact all (i+1) b got

theorem keepGateIff : keepGate q h blocks = none ↔
    q.headerAt h = true ∧ (q.rootsAt h).isSome = true ∧ blocks.length = q.tip-h ∧
      validate q (h+1) blocks = none := by
  cases hdr : q.headerAt h <;> cases r : q.rootsAt h <;> simp [keepGate,missingList,afterSnapshot,hdr,r] <;> grind

theorem unspentIff : inspect m h blocks = .unspent ↔ ∀ b ∈ blocks, m ∉ b.markers := by
  induction blocks generalizing h with
  | nil => simp [inspect]
  | cons b bs ih =>
    by_cases hit : m ∈ b.markers <;> simp [inspect,hit,ih]

theorem earliestIff : inspect m h blocks = .later n ↔
    ∃ before b after, blocks = before ++ b::after ∧
      (∀ x ∈ before, m ∉ x.markers) ∧ m ∈ b.markers ∧ n = h+before.length := by
  induction blocks generalizing h with
  | nil => simp [inspect]
  | cons first rest ih =>
    rw [inspect]
    constructor
    · split
      next member =>
        intro same
        exact ⟨[],first,rest,rfl,by simp,member,(Status.later.inj same).symm⟩
      next absent =>
        intro hit
        obtain ⟨xs,b,ys,eq,miss,member,height⟩ := (ih (h := h+1)).mp hit
        exact ⟨first::xs,b,ys,by simp [eq],by simp [absent]; exact miss,member,by simp; omega⟩
    rintro ⟨xs,b,ys,eq,miss,member,height⟩
    cases xs with
    | nil =>
      simp at eq height
      simp [eq.1,member,height]
    | cons a xs =>
      simp at eq miss
      rw [if_neg (by rw [eq.1]; exact miss.1),ih]
      exact ⟨xs,b,ys,eq.2,miss.2,member,by simp at height; omega⟩

theorem inspectNotSnapshot : inspect m h blocks ≠ .snapshot p a := by
  induction blocks generalizing h with
  | nil => simp [inspect]
  | cons b bs ih => rw [inspect]; split <;> simp [ih]

theorem keptIff : keepUp m q h w blocks = .ok checked ↔
    keepGate q h blocks = none ∧
      ∃ st, status w m h blocks = some st ∧ checked = stamp q m h st := by
  cases gate : keepGate q h blocks <;> cases result : status w m h blocks <;>
    simp [keepUp,gate,result,eq_comm]

theorem laterListsFirst (error : keepGate q h blocks = some e) (m w) :
    keepUp m q h w blocks = .bad e := by simp [keepUp,error]

theorem snapshotWins (valid : keepGate q h blocks = none) (hit : w.member = some (p,a)) (m : Nat) :
    keepUp m q h w blocks = .ok (stamp q m h (.snapshot p a)) := by
  simp [keepUp,valid,status,hit]

theorem unspentExactly : keepUp m q h w blocks = .ok (stamp q m h .unspent) ↔
    keepGate q h blocks = none ∧ w.member = none ∧ w.absent = true ∧
      ∀ b ∈ blocks, m ∉ b.markers := by
  rw [keptIff]
  cases e : w.member <;> cases a : w.absent <;> simp [stamp,status,e,a]
  intro _; rw [eq_comm,unspentIff]

theorem laterExactly : keepUp m q h w blocks = .ok (stamp q m h (.later n)) ↔
    keepGate q h blocks = none ∧ w.member = none ∧ w.absent = true ∧
      inspect m (h+1) blocks = .later n := by
  rw [keptIff]
  cases e : w.member <;> cases a : w.absent <;> simp [stamp,status,e,a,afterSnapshot,eq_comm]

theorem statusForIff : statusFor prior m q = some st ↔
    prior.marker = m ∧ q.network = prior.network ∧ q.tipHash = prior.hash ∧
    q.tip = prior.tip ∧ st = prior.status := by
  simp [statusFor,holds]
  grind

theorem extendsStale (later : prior.tip < q.tip) (m : Nat) :
    statusFor prior m q = none := by
  simp [statusFor,holds,Nat.ne_of_gt later]

#print axioms allDigests
#print axioms keepGateIff
#print axioms unspentIff
#print axioms earliestIff
#print axioms inspectNotSnapshot
#print axioms keptIff
#print axioms laterListsFirst
#print axioms snapshotWins
#print axioms unspentExactly
#print axioms laterExactly
#print axioms statusForIff
#print axioms extendsStale

end Ghost.CanonicalTrees
