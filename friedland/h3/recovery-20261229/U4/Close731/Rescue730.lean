import Direct722
import Bank729
import Span728
namespace RectangularH3.Upper.Ridge.Eight
open Move Link Backwards107 Backwards107.YearEnd CrossRange
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 140000
variable {a b c : ℕ}

def done730 (a b c : ℕ) : Prop :=
  let e:=deficit a b c
  let r:=expected a b c
  let l:=L a b
  buy725 a b e ∧ c*e≤r*l ∧ l+5≤c ∧ 2*l≤e ∧ e+11≤r ∧
    pay700 l e c 9 ∧ scan717 l e c r 9=true
instance (a b c : ℕ) : Decidable (done730 a b c) := by unfold done730;dsimp only;infer_instance

theorem grid730 (h:done730 a b c) : GridSpan a b c (expected a b c) := by
  obtain ⟨fit,price,edge,big,room,pay,scan⟩:=h
  have ha:=fit.1
  have hb:=fit.2.1
  have ll:L a b+2=a+b:=by unfold L;omega
  have rr : expected a b c≤a*b:=by unfold deficit at big;omega
  obtain ⟨q,qt,qp,plan⟩:=offer725 fit
  let mark:=Fin.castLEEmb (show 9+1≤expected a b c by omega)
  have bank:=bank729 (j:=9) (by decide) (by omega) (by omega) rr q qt qp plan mark (Fin (expected a b c-c))
  exact both728 (j:=9) (by omega) (by omega) (by omega) price edge big (by decide) (by omega)
    (by omega) room mark bank pay scan

theorem checked730 : lastSeven.all (fun x=>decide (done730 x.1 x.2.1 x.2.2 ∨ done730 x.2.1 x.1 x.2.2))=true := by
  decide +kernel

theorem swap730 (h:GridSpan b a c (expected b a c)) : GridSpan a b c (expected a b c) := by
  have eq:expected b a c=expected a b c:=by unfold expected;rw [Nat.mul_comm b a,Nat.add_comm b a]
  rw [eq] at h
  exact Boundary.Matching.swap_first h

theorem last730 (h:(a,b,c)∈lastSeven) : GridSpan a b c (expected a b c) := by
  have y : done730 a b c ∨ done730 b a c:=of_decide_eq_true (List.all_eq_true.mp checked730 (a,b,c) h)
  exact y.elim grid730 (fun u=>swap730 (grid730 u))

theorem rescue730 (ha:48≤a) (ab:a≤b) (h:(a,b,c)∈pending) : GridSpan a b c (expected a b c) :=
  (direct722 ha ab h).elim id last730

theorem border730 : ¬buy725 48 49 696 ∧ done730 49 48 226 := by decide +kernel
#print axioms border730
#print axioms rescue730
end RectangularH3.Upper.Ridge.Eight
