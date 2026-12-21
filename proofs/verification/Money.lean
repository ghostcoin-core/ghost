import Funds

namespace Ghost.Opening
open Journal

structure Money where
  incoming : Nat
  outgoing : Nat
  accounts : Wallets

def counterIn : Spend.Slot := (totals,BitVec.ofNat 256 slotIn)
def counterOut : Spend.Slot := (totals,BitVec.ofNat 256 slotOut)

theorem counterKeys :
    counterIn ≠ counterOut ∧ counterIn.1 ≠ Spend.coinAccount ∧
    counterIn.1 ≠ Spend.dataAccount ∧ counterOut.1 ≠ Spend.coinAccount ∧
    counterOut.1 ≠ Spend.dataAccount := by decide +kernel

def funds (f : Frame Notice) : Money where
  incoming := (f.view.get (.storage counterIn)).toNat
  outgoing := (f.view.get (.storage counterOut)).toNat
  accounts := fun a => (f.view.get (.balance a)).toNat

def Money.book (m : Money) (xs : List Holder) (retired : Nat) : Book :=
  ⟨m.incoming,m.outgoing,totalOf m.accounts xs,retired⟩

inductive Line where
  | deposit (v : Spend.Word)
  | spend (v : Spend.Word)
  | account (a : Holder) (v : Spend.Word)
  deriving DecidableEq

def movement : Edit Notice → Option Line
  | .put (.storage p) v =>
    if p = counterIn then some (.deposit v)
    else if p = counterOut then some (.spend v)
    else none
  | .put (.balance a) v => some (.account a v)
  | _ => none

def Money.post (m : Money) : Line → Money
  | .deposit v => { m with incoming := v.toNat }
  | .spend v => { m with outgoing := v.toNat }
  | .account a v => { m with accounts := updated m.accounts a v.toNat }

def Money.apply (m : Money) (ls : List Line) : Money := ls.foldl Money.post m

theorem fundsPush (f : Frame Notice) (e : Edit Notice) :
    funds (f.push e) = (funds f).apply (movement e).toList := by
  cases e with
  | emit => rfl
  | put key v =>
    cases key with
    | balance a =>
      simp [funds,Frame.push,State.write,movement,Money.apply,Money.post]
      funext b
      by_cases h : b = a <;> simp [updated,h]
    | nonce | present => simp [funds,Frame.push,State.write,movement,Money.apply]
    | storage p =>
      by_cases hi : p = counterIn
      · subst p
        simp [funds,Frame.push,State.write,movement,Money.apply,Money.post,counterKeys.1.symm]
      by_cases ho : p = counterOut
      · subst p
        simp [funds,Frame.push,State.write,movement,Money.apply,Money.post,counterKeys.1,hi]
      simp [funds,Frame.push,State.write,movement,Money.apply,hi,ho,Ne.symm hi,Ne.symm ho]

theorem fundsApplied (f : Frame Notice) (es : List (Edit Notice)) :
    funds (f.apply es) = (funds f).apply (es.filterMap movement) := by
  induction es generalizing f with
  | nil => rfl
  | cons e es ih =>
    change funds ((f.push e).apply es) = _
    rw [ih,fundsPush,List.filterMap_cons]
    cases movement e <;> rfl

def storeWord (n : Nat) := BitVec.ofNat 256 n

-- A zero account adjustment touches no balance word. Creating a
-- previously absent object may still update other state components.
def increase (b : Wallets) (a : Holder) (v : Nat) : List Line :=
  if v = 0 then [] else [.account a (storeWord (b a + v))]

def decrease (b : Wallets) (a : Holder) (v : Nat) : List Line :=
  if v = 0 then [] else [.account a (storeWord (b a - v))]

theorem updateSame (b : Wallets) (a : Holder) : updated b a (b a) = b := by
  funext x
  by_cases h : x = a <;> simp [updated,h]

theorem wordExact {n : Nat} (h : n < 2^256) : (storeWord n).toNat = n := by
  rw [storeWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

theorem increased (m : Money) (a : Holder) (v : Nat)
    (fits : m.accounts a + v < 2^256) :
    m.apply (increase m.accounts a v) =
    {m with accounts := credit m.accounts a v} := by
  by_cases z : v = 0
  · simp [increase,Money.apply,credit,z,updateSame]
  simp [increase,Money.apply,Money.post,credit,z,wordExact fits]

theorem decreased (m : Money) (a : Holder) (v : Nat)
    (fits : m.accounts a < 2^256) :
    m.apply (decrease m.accounts a v) =
    {m with accounts := debit m.accounts a v} := by
  by_cases z : v = 0
  · simp [decrease,Money.apply,debit,z,updateSame]
  have bounded : m.accounts a - v < 2^256 := by omega
  simp [decrease,Money.apply,Money.post,debit,z,wordExact bounded]

theorem postAppend (m : Money) (xs ys : List Line) :
    m.apply (xs ++ ys) = (m.apply xs).apply ys := List.foldl_append

end Ghost.Opening
#print axioms Ghost.Opening.counterKeys
#print axioms Ghost.Opening.fundsPush
#print axioms Ghost.Opening.fundsApplied
#print axioms Ghost.Opening.updateSame
#print axioms Ghost.Opening.wordExact
#print axioms Ghost.Opening.increased
#print axioms Ghost.Opening.decreased
#print axioms Ghost.Opening.postAppend
