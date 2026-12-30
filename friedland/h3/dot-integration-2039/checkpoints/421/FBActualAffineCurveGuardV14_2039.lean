import Mathlib.Data.Complex.Basic
import FBActualAffineCurveGoodV14_2039

/- Literal polynomial evaluations; separated from the raw original
   affine data definitions. Entrywise identities stop at the actual
   matrix entry, not polynomial-coefficient extensionality. -/
namespace RectangularH3.PaperPencil
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
set_option autoImplicit false

theorem FBActualCurveData.chart_guard_zero {a b r : Nat} {K R B : Type} {e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)} {mark : K ↪ Fin r} :
    ∀ dat:FBActualCurveData (R:=R) (B:=B) e mark, ((dat.F0*dat.M0).submatrix id Sum.inr).det≠0 → dat.chart.guard.eval 0≠0:=by
  intro dat hC
  have read:(dat.chart.H.submatrix id Sum.inr).map (Polynomial.evalRingHom 0)=
      (dat.F0*dat.M0).submatrix id Sum.inr:=by
    apply Matrix.ext
    intro i j
    change Polynomial.eval 0 (dat.chart.H i (.inr j))=_
    rw [FBActualCurveData.chart_H]
    change (Polynomial.C ((dat.F0*dat.M0) i (.inr j))+
      Polynomial.X*Polynomial.C ((dat.G*dat.M0+dat.F0*dat.M1) i (.inr j))).eval 0=_
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,zero_mul,add_zero]
    rfl
  change (Polynomial.evalRingHom 0) (dat.chart.H.submatrix id Sum.inr).det≠0
  rw [RingHom.map_det]
  change (((dat.chart.H.submatrix id Sum.inr).map (Polynomial.evalRingHom 0))).det ≠ 0
  rw [read]
  exact hC
#check @FBActualCurveData.chart_guard_zero
#print axioms FBActualCurveData.chart_guard_zero
end RectangularH3.PaperPencil
