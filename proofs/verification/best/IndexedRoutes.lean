import ReceiptDepth

namespace Ghost.Best

def seed (h : Nat) :=
  if h ≤ 8192 + 256 then 0 else (h-256-1)/8192*8192

theorem keyInterval {h : Nat} (positive : 0 < h) :
    seed h < h ∧ seed h % 8192 = 0 ∧ h-1-seed h ≤ 8447 := by
  unfold seed
  split <;> omega

def ascend (s : Store) : Nat → Id → Id
  | 0,x => x
  | n+1,x => ascend s n (s.parent x)

theorem follow {s : Store} {b : Path} {i x : Nat}
    (link : Linked s b) (mem : b[i]? = some x) (d : Nat) (limit : d ≤ i) :
    b[i-d]? = some (ascend s d x) := by
  induction d generalizing i x with
  | zero => exact mem
  | succ d ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [ascend,Nat.succ_sub_succ_eq_sub]
      exact ih (link.parent mem) (by omega)

def branchKey (s : Store) (active : Path) (pinned : Nat → Option Id) (h parent : Nat) :=
  if seed h < s.start then pinned (seed h)
  else if lookup s active (h-1) = some parent then lookup s active (seed h)
  else some (ascend s (h-1-seed h) parent)

variable {s : Store} {a b : Path} {i j x : Nat}

theorem olderPin (s : Store) (a : Path) (keys : Nat → Option Id) (h x : Nat)
    (old : seed h < s.start) : branchKey s a keys h x = keys (seed h) :=
  if_pos old

theorem ownAncestor (left : Linked s a) (branch : Linked s b)
    (mem : b[i]? = some x) {h : Nat} (next : h = s.number x+1)
    (recent : s.start ≤ seed h) (keys : Nat → Option Id) :
    branchKey s a keys h x = lookup s b (seed h) := by
  have key := keyInterval (show 0 < h by omega)
  have pos := branch.number mem
  rw [branchKey,if_neg (by omega : ¬ seed h < s.start)]
  split
  · rename_i same
    rw [show h-1 = s.start+i by omega,atOffset] at same
    have shared := sharedPast left branch same mem
    have read := congrArg (fun xs => xs[seed h - s.start]?) shared
    simp only [List.getElem?_take,if_pos (show seed h-s.start < i+1 by omega)] at read
    simp only [lookup,if_neg (by omega : ¬ seed h < s.start)]
    exact read
  · have loc := follow branch mem (h-1-seed h) (by omega)
    rw [lookup,if_neg (by omega : ¬ seed h < s.start),
      show seed h-s.start = i-(h-1-seed h) by omega,loc]

theorem suffixSteps (left : Linked s a) (next : Child s b x) {shared : Nat}
    (tip : b[shared]? = a[shared]?) (valid : shared < b.length) :
    (admit s a b x).reads ≤ b.length - shared + 1 := by
  have right := connected next
  have eq : a[shared]? = (b++[x])[shared]? := by rw [List.getElem?_append_left valid,tip]
  by_cases won : score s a < s.work x
  · by_cases same : a.getLast? = some (s.parent x)
    · have id := sameLast left next.branch (same.trans next.parent.symm)
      subst a
      rw [(extendsTip next).2.2]
      omega
    · have bound := (replaceResult left right).changed shared
      have keep : shared < (replacement s a (b++[x])).keep := by
        apply Nat.lt_of_not_le
        intro h
        exact bound h (by simp; omega) eq
      rw [(reorganises left next won same).2.2,List.length_append,List.length_singleton]
      omega
  · rw [(stays (Nat.le_of_not_gt won) b).2.2]
    omega

end Ghost.Best

#print axioms Ghost.Best.keyInterval
#print axioms Ghost.Best.follow
#print axioms Ghost.Best.olderPin
#print axioms Ghost.Best.ownAncestor
#print axioms Ghost.Best.suffixSteps
