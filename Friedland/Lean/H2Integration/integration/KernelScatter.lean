import RectSound
import MarkCell

/-! A column of the kernel needs only a single free coordinate and a
linear combination of the selected pivot coordinates. Work in the label
group throughout. No long list of globally padded zeros is required. -/
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
open Matrix _root_.Friedland.Word.Sparse _root_.Friedland.Word.Numeric
open _root_.Friedland.Word.Multiplication
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 7300
variable {a h k m f:ℕ} {I:Type} [DecidableEq I] [Fintype I]

def scatter (v:Fin m→I) (u:Fin f→I) (Z:Matrix (Fin m) (Fin f) F) (j:Fin f) (x:I) :=
  (∑ l:Fin m,if v l=x then Z l j else 0)+(if u j=x then (1:F) else 0)

theorem scatter_eval (row:I→F) (v:Fin m→I) (u:Fin f→I)
    (Z:Matrix (Fin m) (Fin f) F) (j:Fin f) :
    ∑ x,row x*scatter v u Z j x=(∑ l,row (v l)*Z l j)+row (u j) := by
  simp only [scatter,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [mul_ite]

theorem scatter_zero (seed:ℕ) (idx:Fin a) (r:Fin m→Eqn a h k)
    (v:Fin m→Slot a h) (u:Fin f→Fin h × Fin h)
    (A Z Y:Array ℕ) (hm:m≤262144)
    (hi:∀ l,(v l).1=idx) (ha:agree seed r v A)
    (hy:∀ i j,cell seed (r i) (idx,u j)=entry (Y[i.val]?.getD 0) j.val)
    (hz:productCheck m m f A Z Y=true) (i:Fin m) (j:Fin f) :
    ∑ x:Fin h × Fin h,(cell seed (r i) (idx,x):F) *
      scatter (fun l => (v l).2) u (decode f (fun l:Fin m => Z[l.val]?.getD 0)) j x=0 := by
  rw [scatter_eval]
  have he:=congrArg (fun Q:Matrix (Fin m) (Fin f) F => Q i j)
    (rectangular_product m m f A Z Y hm hz)
  have hv (l:Fin m):(idx,(v l).2)=v l:=by rw [← hi l]
  simp only [Matrix.mul_apply,Matrix.neg_apply,rectangle] at he
  simp only [hv,ha i,hy i]
  exact eq_neg_iff_add_eq_zero.mp he

#print axioms scatter_eval
#print axioms scatter_zero
end
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark
