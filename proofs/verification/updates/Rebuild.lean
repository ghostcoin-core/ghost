import Inventory

namespace Ghost.Updates

/-- Revision includes the repository and release ref, as in Publication.
    Target identifies the OS and architecture. Companion is the dashboard
    revision pinned by this node source. The compiler is the exact Go
    toolchain directive, independent of the module minimum. -/
structure BuildInput where
  revision : Nat
  target : Nat
  companion : Nat
  compiler : Nat
  deriving DecidableEq

structure ProgramDigests where
  node : Nat
  dashboard : Nat
  deriving DecidableEq

/-- Missing results include failed builds and unverified metadata.
    The two fields name the programs, independent of file listing order. -/
structure BuildRead where
  source : BuildInput
  host : Nat
  goTarget : Nat
  nodeCompiler : Nat
  dashboardCompiler : Nat
  node : Option Nat
  dashboard : Option Nat
  deriving DecidableEq

def completeRead (s : BuildInput) (pair : ProgramDigests) : BuildRead :=
  ⟨s,s.target,s.target,s.compiler,s.compiler,some pair.node,some pair.dashboard⟩

def readBuild (s : BuildInput) (v : BuildRead) : Option ProgramDigests :=
  if v.source = s ∧ v.host = s.target ∧ v.goTarget = s.target ∧
      v.nodeCompiler = s.compiler ∧ v.dashboardCompiler = s.compiler then
    match v.node, v.dashboard with
    | some n, some d => some ⟨n,d⟩
    | _, _ => none
  else none

private theorem completeIff {s : BuildInput} {v : BuildRead} {p : ProgramDigests} :
    readBuild s v = some p ↔ v = completeRead s p := by
  rcases v with ⟨src,h,g,c,k,n,d⟩
  rcases p with ⟨x,y⟩
  cases n <;> cases d <;> simp [readBuild, completeRead] <;> grind

/-- Compare a later build against both outputs of the first. An earlier
    disagreement must not be cleared by a subsequent successful rebuild. -/
def keepBuild (s : BuildInput) (prior : Option ProgramDigests) (v : BuildRead) :
    Option ProgramDigests :=
  match prior, readBuild s v with
  | some p, some q =>
    if p.node = q.node ∧ p.dashboard = q.dashboard then some p else none
  | _, _ => none

private theorem keepIff {s : BuildInput} {v : BuildRead} {p : ProgramDigests}
    {before : Option ProgramDigests} :
    keepBuild s before v = some p ↔ before = some p ∧ v = completeRead s p := by
  rw [← completeIff]
  cases before with
  | none => simp [keepBuild]
  | some a =>
    rcases a with ⟨u,w⟩
    rcases p with ⟨n,d⟩
    cases h : readBuild s v with
    | none => simp [keepBuild,h]
    | some b =>
      rcases b with ⟨x,y⟩
      simp [keepBuild,h]
      grind

def compareBuilds (s : BuildInput) (first second : BuildRead) (rest : List BuildRead) :=
  (second :: rest).foldl (keepBuild s) (readBuild s first)

/-- Includes both local rebuilds, any further cross-job comparison and
    both program labels. In particular an absent result cannot be hidden
    by two equal results elsewhere in the sequence. -/
theorem completeBuilds {s : BuildInput} {a b : BuildRead} {xs : List BuildRead}
    {p : ProgramDigests} :
    compareBuilds s a b xs = some p ↔
      ∀ v ∈ a :: b :: xs, v = completeRead s p := by
  have steps (ys : List BuildRead) (start : Option ProgramDigests) :
      ys.foldl (keepBuild s) start = some p ↔
        start = some p ∧ ∀ v ∈ ys, v = completeRead s p := by
    induction ys generalizing start with
    | nil => simp
    | cons v vs ih => simp only [List.foldl_cons, ih, keepIff, List.forall_mem_cons, and_assoc]
  simp only [compareBuilds, steps, completeIff, List.forall_mem_cons]

/-- Fix one target, version, packer and encoding. The link from the
    program labels to the locally reconstructed archive is an explicit
    premise. CI success alone cannot supply it or authorize publication.
    When the reconstruction is in the checked inventory for this revision,
    every successful rebuild identifies the same live upload and signed
    digest, including after any further matched rebuilds. -/
theorem rebuiltPublication {s : BuildInput} {a b : BuildRead} {xs : List BuildRead}
    {pair : ProgramDigests} {p : Publication} (pack : ProgramDigests → Asset)
    (matched : compareBuilds s a b xs = some pair)
    (bound : p.revision = s.revision) (known : pack pair ∈ p.expected)
    (ok : recordedPublication p = true) :
    p.signedRevision = s.revision ∧
    ∃ u ∈ p.live, u ∈ p.draft ∧ u.1.subject ∈ p.signed ∧
      (∀ v ∈ p.live, v.1.name = u.1.name → v = u) ∧
      ∀ v ∈ a :: b :: xs, (readBuild s v).map pack = some u.1 := by
  obtain ⟨uploads,_,_,signed⟩ := publishedInventory ok
  have h := ok
  simp only [recordedPublication, decide_eq_true_eq] at h
  obtain ⟨_,_,live,_,_,_,_,rev,_⟩ := h
  obtain ⟨u,mem,file⟩ := List.mem_map.mp (live.symm ▸ known : pack pair ∈ p.live.map Prod.fst)
  have subject : u.1.subject ∈ p.signed := (signed _ _).mpr ⟨u,mem,rfl,rfl⟩
  refine ⟨rev.trans bound,u,mem,uploads ▸ mem,subject,?_,?_⟩
  · intro v hv same
    have name := congrArg Asset.name file
    have statement : ((pack pair).name,u.1.digest) ∈ p.signed := by
      rw [← name]
      exact subject
    exact (publishedByName ok mem (uploads ▸ hv) known name
      (Or.inr (same.trans name)) statement).2.1
  · intro v hv
    rw [completeIff.mpr (completeBuilds.mp matched v hv),Option.map_some,file]

end Ghost.Updates

#print axioms Ghost.Updates.completeBuilds
#print axioms Ghost.Updates.rebuiltPublication
