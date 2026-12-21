import FrontStep

/- At level l, a set bit indicates the last complete left subtree.
   There is no constraint on an unused slot. The mathematical layer
   describes the leaves, independently of their compact storage. -/
namespace Ghost.Opening
namespace Frontier

def pairs (K : Hash) (tag : List Nat) (l : Nat) (a : Layer) : Layer :=
  fun j => join K tag l (a (2*j)) (a (2*j+1))

def Represents (K : Hash) (tag : List Nat) (f : Front) :
    Nat → Nat → Nat → Layer → Prop
  | 0, _, n, a => n = 1 → f.finalRoot = a 0
  | h+1, l, n, a =>
    (n % 2 = 1 → f.slots l = a (n-1)) ∧
    Represents K tag f h (l+1) (n/2) (pairs K tag l a)

variable {K : Hash} {tag : List Nat} {h l n : Nat} {a b : Layer} {f g : Front}

theorem start (K tag f h l a) : Represents K tag f h l 0 a := by
  induction h generalizing l a with
  | zero => simp [Represents]
  | succ h ih => exact ⟨fun e => by contradiction,ih _ _⟩

theorem restrict (model : Represents K tag f h l n a)
    (higher : ∀ i ≥ l, f.slots i = g.slots i) (final : f.finalRoot = g.finalRoot)
    (prior : ∀ i < n, a i = b i) : Represents K tag g h l n b := by
  induction h generalizing l n a b with
  | zero =>
    rw [Represents] at model ⊢
    intro full
    rw [← final,model full,prior 0 (by omega)]
  | succ h ih =>
    rw [Represents] at model ⊢
    constructor
    · intro bit
      rw [← higher l (by omega),model.1 bit,prior (n-1) (by omega)]
    · refine ih model.2 (fun i hi => higher i (by omega)) ?_
      intro i hi
      simp only [pairs,prior (2*i) (by omega),prior (2*i+1) (by omega)]

theorem mergePatch (K tag l a n v) (odd : n % 2 = 1) :
    pairs K tag l (patch a n v) =
      patch (pairs K tag l a) (n/2) (join K tag l (a (n-1)) v) := by
  funext i
  by_cases same : i = n/2
  · have low : 2*i = n-1 := by omega
    have high : 2*i+1 = n := by omega
    simp only [pairs,patch,if_pos same,if_pos high,if_neg (show 2*i ≠ n by omega)]
    rw [low]
  · simp only [pairs,patch,if_neg same,if_neg (show 2*i ≠ n by omega),
      if_neg (show 2*i+1 ≠ n by omega)]

theorem modelStep (model : Represents K tag f h l n a) (room : n < 2^h)
    (v : Digest) :
    Represents K tag (append K tag f h l n v) h l (n+1) (patch a n v) := by
  induction h generalizing l n a v with
  | zero =>
    have hn : n = 0 := by omega
    simp [hn,Represents,append,patch]
  | succ h ih =>
    rw [Represents] at model ⊢
    rw [append]
    split
    next even =>
      constructor
      · intro _
        simp only [patch,Nat.add_sub_cancel,ite_true]
      · rw [show (n+1)/2 = n/2 by omega]
        refine restrict model.2 ?_ rfl ?_
        · intro i hi
          simp only [patch,if_neg (show i ≠ l by omega)]
        · intro i hi
          simp only [pairs,patch,if_neg (show 2*i ≠ n by omega),
            if_neg (show 2*i+1 ≠ n by omega)]
    next other =>
      have odd : n % 2 = 1 := by omega
      rw [Nat.pow_succ] at room
      rw [model.1 odd,mergePatch _ _ _ _ _ _ odd,show (n+1)/2 = n/2+1 by omega]
      exact ⟨fun bad => by omega,ih model.2 (by omega) _⟩

end Frontier

end Ghost.Opening
#print axioms Ghost.Opening.Frontier.start
#print axioms Ghost.Opening.Frontier.restrict
#print axioms Ghost.Opening.Frontier.mergePatch
#print axioms Ghost.Opening.Frontier.modelStep
