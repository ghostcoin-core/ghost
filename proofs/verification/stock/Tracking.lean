import Inventory
import SupplyEquation

namespace Ghost.Stock
open Ghost.Opening Ghost.Journal Ghost.Supply

def Balanced (s : State) (i : Inventory) := s.pool.incoming = s.pool.outgoing + total i

def Follows (f : Frame Notice) (i : Inventory) (a : Operation) (j : Inventory) :=
  if (a.call.execute f).2 then Applied a.terms i a.call.request j else i = j

inductive Track : Frame Notice → Inventory → List Operation → Inventory → Prop
  | nil (f i) : Track f i [] i
  | cons {f i j a rest t} (first : Follows f i a j)
      (later : Track (a.call.execute f).1 j rest t) : Track f i (a :: rest) t

variable {K : Hash} {w : Watch} {f : Frame Notice} {i j : Inventory}
  {a : Operation} {ops : List Operation}

theorem ignored (h : Follows f i a j) (failed : (a.call.execute f).2 = false) : i = j := by
  simpa [Follows,failed] using h

theorem oneFlow (check : Call.Checked K w a.call) (h : Follows f i a j) :
    total i + a.flow f inflow = total j + a.flow f outflow := by
  cases ok : (a.call.execute f).2 with
  | false => simp [Operation.flow,ok,ignored h ok]
  | true =>
    simp only [Follows,ok,if_true] at h
    simpa only [Operation.flow,ok,if_true] using appliedValue h (fun _ => admissionProof check ok)

theorem netFlow (checks : CallsChecked K w (ops.map Operation.call)) (h : Track f i ops j) :
    total i + volume inflow f ops = total j + volume outflow f ops := by
  induction h with
  | nil => rfl
  | @cons f i mid a rest t first _ ih =>
    have once := oneFlow (checks a.call List.mem_cons_self) first
    have tail := ih (fun c mem => checks c (List.mem_cons_of_mem a.call mem))
    simp only [volume]
    omega

theorem batchBalance {xs lost held slots}
    (ok : Safe xs (frameState f held slots lost))
    (prior : Balanced (frameState f held slots lost) i)
    (checks : CallsChecked K w (ops.map Operation.call)) (cover : Covered xs f ops)
    (trace : Track f i ops j) :
    Balanced (frameState (lastFrame f ops) held slots (lost + volume retiredBy f ops)) j := by
  have start := ok.backed
  have limit := ok.bound
  simp only [frameState] at start
  simp only [stock, frameState, Escrow.value] at limit
  have initial : Backed (funds f) xs lost := by
    refine ⟨ok.distinct, ⟨start.covered, start.fits.1⟩, ?_⟩
    simp only [Money.book, Book.stock, Book.held]
    omega
  obtain ⟨moneyIn,moneyOut⟩ := counterHistory checks initial cover
  have flow := netFlow checks trace
  simp only [Balanced,frameState] at prior ⊢
  omega

end Ghost.Stock

#print axioms Ghost.Stock.ignored
#print axioms Ghost.Stock.oneFlow
#print axioms Ghost.Stock.netFlow
#print axioms Ghost.Stock.batchBalance
