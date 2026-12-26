import CoinStream

namespace Ghost.StreamPaths
open Ghost.Opening Ghost.Opening.Frontier

-- Only these 32 siblings appear in a returned Rust array.
abbrev Saved := Nat × (Fin depth → Digest)

def takeOne (K : Hash) (tag : List Nat) (s : Coins) : Option Saved × Coins :=
  let out := freeze K tag depth s
  (out.rows.getLast?.map fun r => (r.item,fun j => r.path j.val),out.after)

def reference (K : Hash) (tag : List Nat) (a : Layer) (sel : Option Nat) : Option Saved :=
  sel.map fun p => (p,fun j => levels K tag 0 a j.val (adjacent (p / 2^j.val)))

variable {K : Hash} {tag : List Nat} {s t : Coins} {a path : Layer} {p : Nat}
  {r : Request} {sel : Option Nat}

theorem singletonOf {rows : List (Entry Nat)} (eq : positions rows = [(p,p)]) :
    ∃ path, rows = [⟨p,p,path⟩] := by
  obtain ⟨⟨pos,item,path⟩,rest,rfl,head,tail⟩ := List.map_eq_cons_iff.mp eq
  simp at tail head
  exact ⟨path,by simp [tail,head]⟩

theorem takeExact (v : Valid K tag depth s a) (one : selected s sel) :
    (takeOne K tag s).1 = reference K tag a sel ∧
    Valid K tag depth (takeOne K tag s).2 a ∧ selected (takeOne K tag s).2 none ∧
    (freeze K tag depth s).rows.length ≤ 1 := by
  obtain ⟨_,order,after,_,_⟩ := freezeRead v
  rw [one] at order
  refine ⟨?_,after,rfl,?_⟩
  · cases sel with
    | none =>
      simp [positions] at order
      simp [takeOne,order,reference]
    | some p =>
      obtain ⟨path,eq⟩ := singletonOf order
      have saved := freezeResult v (i := 0) (r := ⟨p,p,path⟩) (by rw [eq]; rfl)
      have paths : (fun j : Fin depth => path j.val) =
          fun j : Fin depth => levels K tag 0 a j.val (adjacent (p / 2^j.val)) :=
        funext fun j => saved.1 _ j.isLt
      simp [takeOne,reference,eq,paths]
  · have len := congrArg List.length order
    simp only [positions,List.length_map] at len
    rw [len]
    cases sel <;> simp

-- Two states need not agree in dormant offsets, unfinished upper path
-- bytes or cache warmth. Both are at the same prefix with the same pick.
def Together (K : Hash) (tag : List Nat) (s t : Coins) :=
  ∃ a sel, Valid K tag depth s a ∧ Valid K tag depth t a ∧
    s.count = t.count ∧ selected s sel ∧ selected t sel

theorem resumeSaved (v : Valid K tag depth s a) (one : selected s (some p))
    (inside : p < s.count) (done : Finished K tag path depth 0 p a) :
    let back := resume K tag (freeze K tag depth s).after p (a p) path
    back.1 = 0 ∧ Together K tag s back.2 := by
  obtain ⟨_,_,after,free,_⟩ := freezeRead v
  have ok : (resume K tag (freeze K tag depth s).after p (a p) path).1 = 0 := by
    rw [resumeAccept]
    exact ⟨free,inside,v.present p inside,
      (finishedRoot done (Nat.lt_of_lt_of_le inside v.tree.fits)).trans (prefixCorrect after).symm⟩
  obtain ⟨valid,chosen⟩ := resumeValid after ok done
  exact ⟨ok,a,some p,v,valid,by rw [resumeSuccess ok]; rfl,one,chosen⟩

theorem lockStep (pair : Together K tag s t) (req : Request) :
    (push K tag s req).1 = (push K tag t req).1 ∧
    Together K tag (push K tag s req).2 (push K tag t req).2 := by
  obtain ⟨a,sel,vs,vt,eq,ss,st⟩ := pair
  have codes : (push K tag s req).1 = (push K tag t req).1 := by simp only [push,eq]
  refine ⟨codes,?_⟩
  by_cases ok : (push K tag s req).1 = 0
  · have ot := codes.symm.trans ok
    obtain ⟨ls,cs,_⟩ := pushValid vs ok
    obtain ⟨lt,ct,_⟩ := pushValid vt ot
    rw [← eq] at lt
    exact ⟨_,_,ls,lt,by rw [cs,ct,eq],pushSelect ss ok,pushSelect st ot⟩
  · have ot : (push K tag t req).1 ≠ 0 := codes ▸ ok
    rw [pushRefusal ok,pushRefusal ot]
    exact ⟨a,sel,vs,vt,eq,ss,st⟩

-- Include refusals and root reads between batches. A rejected append
-- contributes its ordered error code and the next attempt still runs.
inductive Action
  | append (req : Request)
  | root

inductive Result
  | status (code : Nat)
  | root (hash : Digest)

def run (K : Hash) (tag : List Nat) : Coins → List Action → List Result × Coins
  | s, [] => ([],s)
  | s, action :: rest =>
    let out := match action with
      | .append req => let next := push K tag s req; (Result.status next.1,next.2)
      | .root => let next := read K tag depth s; (Result.root next.1,next.2)
    let later := run K tag out.2 rest
    (out.1 :: later.1,later.2)

theorem runSame (pair : Together K tag s t) (actions : List Action) :
    (run K tag s actions).1 = (run K tag t actions).1 ∧
    Together K tag (run K tag s actions).2 (run K tag t actions).2 := by
  induction actions generalizing s t with
  | nil => exact ⟨rfl,pair⟩
  | cons act xs ih =>
    cases act with
    | append req =>
      obtain ⟨code,step⟩ := lockStep pair req
      obtain ⟨later,last⟩ := ih step
      have first := congr (congrArg List.cons (congrArg Result.status code)) later
      exact ⟨first,last⟩
    | root =>
      obtain ⟨a,sel,vs,vt,eq,ss,st⟩ := pair
      have root : (read K tag depth s).1 = (read K tag depth t).1 :=
        (prefixCorrect vs).trans (prefixCorrect vt).symm
      have step : Together K tag (read K tag depth s).2 (read K tag depth t).2 :=
        ⟨a,sel,(rootRead vs).2,(rootRead vt).2,eq,ss,st⟩
      obtain ⟨later,last⟩ := ih step
      have first := congr (congrArg List.cons (congrArg Result.root root)) later
      exact ⟨first,last⟩

def observe (K : Hash) (tag : List Nat) (s : Coins) (actions : List Action) :=
  let out := run K tag s actions
  (out.1,out.2.count,prefixRoot K tag depth out.2,(takeOne K tag out.2).1)

theorem sameObservation (pair : Together K tag s t) (actions : List Action) :
    observe K tag s actions = observe K tag t actions := by
  obtain ⟨outputs,a,sel,vs,vt,eq,ss,st⟩ := runSame pair actions
  simp only [observe,outputs,eq,prefixCorrect vs,prefixCorrect vt,(takeExact vs ss).1,
    (takeExact vt st).1]

theorem fromEmpty (K tag) (actions : List Action) :
    let out := (run K tag (startState Nat) actions).2
    ∃ a sel, Valid K tag depth out a ∧ selected out sel := by
  have start : Together K tag (startState Nat) (startState Nat) :=
    ⟨_,none,initially ..,initially ..,rfl,rfl,rfl⟩
  obtain ⟨a,sel,v,_,_,one,_⟩ := (runSame start actions).2
  exact ⟨a,sel,v,one⟩

theorem transfer {other : Layer} {h l : Nat} (done : Finished K tag path h l p a)
    (eq : ∀ j, l ≤ j → j < l+h → other j = path j) : Finished K tag other h l p a := by
  induction h generalizing l p a with
  | zero => trivial
  | succ h ih =>
    exact ⟨(eq l (by omega) (by omega)).trans done.1,ih done.2 (fun j j1 j2 => eq j (by omega) (by omega))⟩

-- At a real freeze, reopening exactly the returned 32-element array with
-- its leaf succeeds. No condition on bytes outside that array is needed.
-- Compare every later status and read, final count, root and selected path.
theorem resumeReplay (v : Valid K tag depth s a) (one : selected s (some p))
    (saved : (takeOne K tag s).1 = some (p,fun j => path j.val)) :
    let back := resume K tag (takeOne K tag s).2 p (a p) path
    back.1 = 0 ∧ ∀ actions, observe K tag s actions = observe K tag back.2 actions := by
  obtain ⟨old,eq⟩ := singletonOf ((freezeRead v).2.1.trans one)
  obtain ⟨inside,done⟩ := freezeEntry v (i := 0) (r := ⟨p,p,old⟩) (by rw [eq]; rfl)
  have bytes : (fun j : Fin depth => old j.val) = (fun j : Fin depth => path j.val) := by
    simpa [takeOne,eq] using saved
  have mapped : Finished K tag path depth 0 p a :=
    transfer done (fun j _ hj => congrFun bytes.symm ⟨j,by simpa using hj⟩)
  obtain ⟨ok,pair⟩ := resumeSaved v one inside mapped
  exact ⟨ok,sameObservation pair⟩

end Ghost.StreamPaths

#print axioms Ghost.StreamPaths.singletonOf
#print axioms Ghost.StreamPaths.takeExact
#print axioms Ghost.StreamPaths.resumeSaved
#print axioms Ghost.StreamPaths.lockStep
#print axioms Ghost.StreamPaths.runSame
#print axioms Ghost.StreamPaths.sameObservation
#print axioms Ghost.StreamPaths.fromEmpty
#print axioms Ghost.StreamPaths.transfer
#print axioms Ghost.StreamPaths.resumeReplay
