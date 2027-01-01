import U2G158
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
  RectangularH3.Reduction980 RectangularH3.DuetU2 Submodule
namespace RectangularH3.U2Jan
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 72000000
set_option maxRecDepth 50000
variable {a b c r:ℕ}
local instance decideCut157 (a l e c r k i:ℕ):Decidable (V24U2.cut a l e c r k i):=by
  unfold V24U2.cut
  split
  · unfold V24U2.bounded
    infer_instance
  · infer_instance

def tests157 (a b c r k:Nat):Bool:=
  check54 (fun i=>decide (V24U2.cut a (L a b) (a*b-r) c r k i)) (L a b)

theorem via157 {j:Nat} (h:base a b c) (ha:7≤a) (hj:j+1<a)
    (fit:Bank29.Feasible a b (deficit a b c) j)
    (lo:3≤j+1 ∧ j+1≤a ∧ 2*j≤b ∧ L a b<c ∧ L a b≤deficit a b c ∧
      deficit a b c+(j+1+1)≤expected a b c ∧ deficit a b c≤(j+1)*(L a b-(j+1)+1))
    (ok:tests157 a b c (expected a b c) (j+1)=true):False:=by
  refine (fromS (firstFacts (project h)).1).2.2.1 (.inr ⟨j,ha,hj,fit,.inr ?_⟩)
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=lo
  refine ⟨h1,h2,by simpa using h3,h4,h5,h6,h7,fun i=>?_⟩
  exact of_decide_eq_true (read54 ok i.isLt)

theorem nobank55x1020 (h:base 37 55 1020):False:=by
  apply via157 (j:=4) h <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)
theorem nobank56x1038 (h:base 37 56 1038):False:=by
  apply via157 (j:=4) h <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)
theorem nobank56x1031 (h:base 37 56 1031):False:=by
  apply via157 (j:=4) h <;> first | decide +kernel | (unfold Bank29.Feasible;decide +kernel)
#print axioms nobank56x1031
end
end RectangularH3.U2Jan
