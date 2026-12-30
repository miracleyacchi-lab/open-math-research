import Mathlib.Data.Complex.Basic
import FBActualAffineCurveDefsV11_2039

/- Literal polynomial evaluations; separated from the raw original
   affine data definitions. Entrywise identities stop at the actual
   matrix entry, not polynomial-coefficient extensionality. -/
namespace RectangularH3.PaperPencil
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
set_option autoImplicit false

theorem FBActualCurveData.const_matrix_product {I N O:Type*} [Fintype N] (A:Matrix I N ℂ) (B:Matrix N O ℂ):
    A.map (Polynomial.C:ℂ→+*Polynomial ℂ)*B.map (Polynomial.C:ℂ→+*Polynomial ℂ)=
      (A*B).map (Polynomial.C:ℂ→+*Polynomial ℂ):=by
  apply Matrix.ext
  intro i j
  change (∑ n:N,Polynomial.C (A i n)*Polynomial.C (B n j))=
    Polynomial.C (∑ n:N,A i n*B n j)
  rw [map_sum]
  simp only [map_mul]

theorem FBActualCurveData.chart_H {a b r : Nat} {K R B : Type} {e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)} {mark : K ↪ Fin r} :
    ∀ dat:FBActualCurveData (R:=R) (B:=B) e mark,
    dat.chart.H=(dat.F0*dat.M0).map (Polynomial.C:ℂ→+*Polynomial ℂ)+
      (Polynomial.X:Polynomial ℂ)•((dat.G*dat.M0+dat.F0*dat.M1).map (Polynomial.C:ℂ→+*Polynomial ℂ)):=by
  intro dat
  apply Matrix.ext
  intro i j
  change dat.H i j=_
  simp only [FBActualCurveData.H,FBActualCurveData.const_matrix_product,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,map_add]

theorem FBActualCurveData.chart_M_eval {a b r : Nat} {K R B : Type} {e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)} {mark : K ↪ Fin r} :
    ∀ (dat:FBActualCurveData (R:=R) (B:=B) e mark) (t:ℂ),
    dat.chart.M.map (Polynomial.evalRingHom t)=
      fbFrameCoeff e (fbAffine dat.X0 dat.X1 t) (fbAffine dat.Y0 dat.Y1 t) dat.C0:=by
  intro dat t
  apply Matrix.ext
  intro w q
  change (Polynomial.C (dat.M0 w q)+Polynomial.X*Polynomial.C (dat.M1 w q)+
    Polynomial.X^2*Polynomial.C (dat.M2 w q)).eval t=_
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
  rcases q with l|j
  · simp only [FBActualCurveData.M0,fbDiagM0,FBActualCurveData.M1,FBActualCurveData.M2,fbFrameCoeff,fbAffine,Matrix.add_apply]
    ring
  · simp [FBActualCurveData.M0,fbDiagM0,FBActualCurveData.M1,FBActualCurveData.M2,fbFrameCoeff]

theorem FBActualCurveData.chart_zero_rad {a b r : Nat} {K R B : Type} {e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)} {mark : K ↪ Fin r} :
    ∀ dat:FBActualCurveData (R:=R) (B:=B) e mark,
    (∀ u l,(dat.F0*dat.M0) u (.inl l)=0) →
    (∀ u l,(dat.G*dat.M0+dat.F0*dat.M1) u (.inl l)=0) →
    ∀u l,dat.chart.H u (.inl l)=0:=by
  intro dat h0 h1 u l
  rw [FBActualCurveData.chart_H]
  change Polynomial.C ((dat.F0*dat.M0) u (.inl l))+
    Polynomial.X*Polynomial.C ((dat.G*dat.M0+dat.F0*dat.M1) u (.inl l))=0
  rw [h0,h1,map_zero,mul_zero,add_zero]

#check @FBActualCurveData.const_matrix_product
#print axioms FBActualCurveData.const_matrix_product
#check @FBActualCurveData.chart_H
#print axioms FBActualCurveData.chart_H
#check @FBActualCurveData.chart_M_eval
#print axioms FBActualCurveData.chart_M_eval
#check @FBActualCurveData.chart_zero_rad
#print axioms FBActualCurveData.chart_zero_rad
end RectangularH3.PaperPencil
