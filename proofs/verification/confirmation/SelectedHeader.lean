import PairedLists
import BranchLink

namespace Ghost.Confirmation

-- Network is an equality token for genesis and network parameters.
-- Genesis is also exposed separately for CommitFunding::confirm.
structure View where
  network : Nat
  genesis : Nat
  tip : Nat
  first : Nat
  headers : List Header
  hashes : List Nat
  parent : Option Nat
  deriving DecidableEq

def headerAt (c : View) (h : Nat) : Option Header :=
  if h < c.first then none else c.headers[h-c.first]?

def hashAt (c : View) (h : Nat) : Option Nat :=
  if h < c.first then (if h+1 = c.first then c.parent else none) else c.hashes[h-c.first]?

structure Inclusion where
  network : Nat
  height : Nat
  block : Nat
  index : Nat
  digest : Nat
  deriving DecidableEq

def stamp (current : View) (height block sent : Nat) (p : Pair) : Inclusion :=
  ⟨current.network,height,block,p.index,sent⟩

def included (o : Codec) (c : View) (h sent : Nat) (b : Body) : Verdict (Inclusion × Pair) :=
  pass (h != 0) .block <|
  need (headerAt c h) .block fun header =>
  need (hashAt c h) .block fun block =>
  thenCheck (checkPair o header sent b) fun p => .ok (stamp c h block sent p,p)

def includedAt (o : Codec) (c : View) (h sent : Nat) (b : Body) (i : Inclusion) (p : Pair) :=
  h ≠ 0 ∧ ∃ header block, headerAt c h = some header ∧ hashAt c h = some block ∧
    certified o header sent b p ∧ i = stamp c h block sent p

theorem includedIff (o : Codec) (c : View) (h sent : Nat) (b : Body) (i : Inclusion) (p : Pair) :
    included o c h sent b = .ok (i,p) ↔ includedAt o c h sent b i p := by
  simp only [included,passIff,bne_iff_ne,needIff,thenIff,pairIff,Verdict.ok.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨nz,header,held,block,hash,_,valid,rfl,rfl⟩
    exact ⟨nz,header,block,held,hash,valid,rfl⟩
  · rintro ⟨nz,header,block,held,hash,valid,rfl⟩
    exact ⟨nz,header,held,block,hash,p,valid,rfl,rfl⟩

theorem inclusionEvidence {o : Codec} {c : View} {h sent : Nat} {b : Body}
    {i : Inclusion} {p : Pair} (ok : includedAt o c h sent b i p) :
    i.network = c.network ∧ i.height = h ∧ i.digest = sent ∧ hashAt c h = some i.block ∧
    i.index = p.index ∧ b.txs[i.index]? = some p.tx ∧ b.receipts[i.index]? = some p.receipt ∧
    o.digest p.tx = sent ∧ i.index < maxItems := by
  obtain ⟨_,header,block,_,hash,valid,rfl⟩ := ok
  obtain ⟨tx,r,d,_,bound⟩ := samePosition ((pairIff ..).mpr valid)
  exact ⟨rfl,rfl,rfl,hash,rfl,tx,r,d,bound⟩

def depthAt (i : Inclusion) (c : View) : Verdict Nat :=
  pass (i.network == c.network) .network <|
  pass ((headerAt c i.height).isSome && decide (hashAt c i.height = some i.block)) .block <|
  pass (decide (i.height ≤ c.tip)) .block (.ok (c.tip-i.height))

def settledAt (i : Inclusion) (c : View) : Verdict Bool :=
  thenCheck (depthAt i c) (fun depth => .ok (decide (2 ≤ depth)))

theorem depthIff (i : Inclusion) (c : View) (n : Nat) :
    depthAt i c = .ok n ↔ i.network = c.network ∧ (headerAt c i.height).isSome = true ∧
      hashAt c i.height = some i.block ∧ i.height ≤ c.tip ∧ n = c.tip-i.height := by
  simp only [depthAt,passIff,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq,
    Verdict.ok.injEq,and_assoc]
  grind

theorem settledIff (i : Inclusion) (c : View) :
    settledAt i c = .ok true ↔ i.network = c.network ∧ (headerAt c i.height).isSome = true ∧
      hashAt c i.height = some i.block ∧ i.height+2 ≤ c.tip := by
  simp only [settledAt,thenIff,depthIff,Verdict.ok.injEq,decide_eq_true_eq]
  constructor
  · rintro ⟨n,⟨network,held,block,_,rfl⟩,deep⟩
    exact ⟨network,held,block,by omega⟩
  · rintro ⟨network,held,block,deep⟩
    exact ⟨_,⟨network,held,block,by omega,rfl⟩,by omega⟩

theorem parentOnly {i : Inclusion} {c : View} (same : i.network = c.network)
    (parent : c.parent = some i.block) (atParent : i.height + 1 = c.first) :
    hashAt c i.height = some i.block ∧ depthAt i c = .failed .block ∧
    settledAt i c = .failed .block := by
  have before : i.height < c.first := by omega
  simp [hashAt,headerAt,before,atParent,parent,depthAt,settledAt,same,pass,thenCheck]

theorem displaced {i : Inclusion} {c : View} (same : i.network = c.network)
    (changed : hashAt c i.height ≠ some i.block) :
    depthAt i c = .failed .block ∧ settledAt i c = .failed .block := by
  simp [depthAt,settledAt,same,changed,pass,thenCheck]

theorem wrongNetwork {i : Inclusion} {c : View} (wrong : i.network ≠ c.network) :
    settledAt i c = .failed .network := by
  simp [settledAt,depthAt,wrong,pass,thenCheck]

-- Exact agreement with the already verified indexed best-branch view.
def represents (c : View) (s : Ghost.Best.Store) (path : Ghost.Best.Path) :=
  c.first = s.start ∧ c.hashes = path ∧ c.headers.length = path.length ∧
    c.tip = Ghost.Best.height s path

def Inclusion.branch (i : Inclusion) : Ghost.Best.Inclusion := ⟨i.network,i.height,i.block⟩

variable {c : View} {s : Ghost.Best.Store} {path : Ghost.Best.Path}

theorem heldIff (aligned : represents c s path) (h block : Nat) :
    (headerAt c h).isSome = true ∧ hashAt c h = some block ↔
      Ghost.Best.lookup s path h = some block := by
  obtain ⟨first,hashes,sizes,_⟩ := aligned
  by_cases low : h < s.start
  · simp [headerAt,Ghost.Best.lookup,first,low]
  · have existsHeader : path[h-s.start]? = some block → h-s.start < c.headers.length := by
      intro cell
      obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp cell
      rwa [sizes]
    simp only [headerAt,hashAt,Ghost.Best.lookup,first,low,if_false,hashes]
    exact ⟨And.right,fun yes => ⟨by simp [List.getElem?_eq_getElem (existsHeader yes)],yes⟩⟩

theorem depthBridge (aligned : represents c s path) (i : Inclusion) (n : Nat) :
    depthAt i c = .ok n ↔
      Ghost.Best.depth s path c.network i.branch = some n := by
  rw [depthIff]
  have present := heldIff aligned i.height i.block
  simp only [Ghost.Best.depth,Inclusion.branch]
  rw [aligned.2.2.2]
  grind

theorem settlementBridge (aligned : represents c s path) (i : Inclusion) :
    settledAt i c = .ok true ↔ Ghost.Best.settled s path c.network i.branch = some true := by
  simp only [settledAt,thenIff,depthBridge aligned,Verdict.ok.injEq,Ghost.Best.settled,
    Option.map_eq_some_iff]

theorem countBridge (aligned : represents c s path) (linked : Ghost.Best.Linked s path)
    (i : Inclusion) :
    settledAt i c = .ok true ↔ i.network = c.network ∧ s.number i.block = i.height ∧
      ∃ n ≥ 3, Ghost.Best.confirms s path i.block = some n := by
  rw [settlementBridge aligned,Ghost.Best.twoAbove linked]
  rfl

theorem replaced {old : Ghost.Best.Path} {i : Inclusion} {k : Nat}
    (aligned : represents c s path) (oldChain : Ghost.Best.Linked s old)
    (newChain : Ghost.Best.Linked s path) (loc : old[k]? = some i.block)
    (cut : (Ghost.Best.replacement s old path).keep ≤ k) :
    settledAt i c ≠ .ok true := by
  have removed := Ghost.Best.orphansLoseDepth (p := i.branch) (network := c.network)
    oldChain newChain loc cut
  rw [Ne,settlementBridge aligned,removed]
  simp

theorem tooShallow (i : Inclusion) (current : View) :
    settledAt i current = .ok false ↔ i.network = current.network ∧
      (headerAt current i.height).isSome = true ∧ hashAt current i.height = some i.block ∧
      i.height ≤ current.tip ∧ current.tip < i.height+2 := by
  simp only [settledAt,thenIff,depthIff,Verdict.ok.injEq,decide_eq_false_iff_not]
  constructor
  · rintro ⟨_,⟨net,held,hash,le,rfl⟩,early⟩
    exact ⟨net,held,hash,le,by omega⟩
  · rintro ⟨net,held,hash,le,early⟩
    exact ⟨_,⟨net,held,hash,le,rfl⟩,by omega⟩

-- An orphan is an error even if the replacement branch is shorter.
-- Waiting on the same inclusion is reserved for an active shallow block.
theorem orphanError {old : Ghost.Best.Path} {i : Inclusion} {k : Nat}
    (aligned : represents c s path) (oldChain : Ghost.Best.Linked s old)
    (newChain : Ghost.Best.Linked s path) (loc : old[k]? = some i.block)
    (cut : (Ghost.Best.replacement s old path).keep ≤ k) (same : i.network = c.network) :
    depthAt i c = .failed .block ∧ settledAt i c = .failed .block := by
  have absent := Ghost.Best.orphaned oldChain newChain loc cut
  have invalid : Ghost.Best.lookup s path i.height ≠ some i.block :=
    fun yes => absent ((Ghost.Best.indexed newChain).mp yes).2
  have broken := mt (heldIff aligned i.height i.block).mp invalid
  by_cases held : (headerAt c i.height).isSome = true
  · exact displaced same (fun hash => broken ⟨held,hash⟩)
  · simp [depthAt,settledAt,pass,thenCheck,same,held]

end Ghost.Confirmation

#print axioms Ghost.Confirmation.includedIff
#print axioms Ghost.Confirmation.inclusionEvidence
#print axioms Ghost.Confirmation.depthIff
#print axioms Ghost.Confirmation.settledIff
#print axioms Ghost.Confirmation.parentOnly
#print axioms Ghost.Confirmation.displaced
#print axioms Ghost.Confirmation.wrongNetwork
#print axioms Ghost.Confirmation.heldIff
#print axioms Ghost.Confirmation.depthBridge
#print axioms Ghost.Confirmation.settlementBridge
#print axioms Ghost.Confirmation.countBridge
#print axioms Ghost.Confirmation.replaced
#print axioms Ghost.Confirmation.tooShallow
#print axioms Ghost.Confirmation.orphanError
