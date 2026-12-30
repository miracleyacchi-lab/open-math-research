import FBActualAffineCurveDefsV8_2039

/- Literal polynomial evaluations; separated from the raw original
   affine data definitions. Entrywise identities stop at the actual
   matrix entry, not polynomial-coefficient extensionality. -/
namespace RectangularH3.PaperPencil
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
set_option Elab.async false
noncomputable section
section Coefficients
variable {a b r:Nat} {K R B:Type}
local notation "E" => Fin (a*b-r)
local notation "U" => Fin a×Fin b
local notation "W" => Fin r⊕E
local notation "J" => HighRealRows2227 K R B
namespace FBActualCurveData
variable {e:U≃W} {mark:K↪Fin r}
local notation "AD" => FBActualCurveData (R:=R) (B:=B) e mark

theorem const_matrix_product {I N O:Type*} [Fintype N] (A:Matrix I N ℂ) (B:Matrix N O ℂ):
    A.map (Polynomial.C:ℂ→+*Polynomial ℂ)*B.map (Polynomial.C:ℂ→+*Polynomial ℂ)=
      (A*B).map (Polynomial.C:ℂ→+*Polynomial ℂ):=by
  apply Matrix.ext
  intro i j
  change (∑ n:N,Polynomial.C (A i n)*Polynomial.C (B n j))=
    Polynomial.C (∑ n:N,A i n*B n j)
  rw [map_sum]
  simp only [map_mul]

theorem chart_H (dat:AD):
    dat.chart.H=(dat.F0*dat.M0).map (Polynomial.C:ℂ→+*Polynomial ℂ)+
      (Polynomial.X:Polynomial ℂ)•((dat.G*dat.M0+dat.F0*dat.M1).map (Polynomial.C:ℂ→+*Polynomial ℂ)):=by
  apply Matrix.ext
  intro i j
  change dat.H i j=_
  simp only [H,const_matrix_product,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,map_add]

theorem chart_M_eval (dat:AD) (t:ℂ):
    dat.chart.M.map (Polynomial.evalRingHom t)=
      fbFrameCoeff e (fbAffine dat.X0 dat.X1 t) (fbAffine dat.Y0 dat.Y1 t) dat.C0:=by
  apply Matrix.ext
  intro w q
  change (Polynomial.C (dat.M0 w q)+Polynomial.X*Polynomial.C (dat.M1 w q)+
    Polynomial.X^2*Polynomial.C (dat.M2 w q)).eval t=_
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
  rcases q with l|j
  · simp only [M0,M1,M2,fbFrameCoeff,fbAffine,Matrix.add_apply]
    ring
  · simp [M0,M1,M2,fbFrameCoeff]

theorem chart_P_eval (dat:AD) (t:ℂ):
    dat.chart.P.map (Polynomial.evalRingHom t)=
      fbRecordLeft mark e (fbAffine dat.X0 dat.X1 t) (fbAffine dat.Y0 dat.Y1 t) (fbAffine dat.DY0 dat.DY1 t)+
        fbRecordRight mark e (fbAffine dat.Y0 dat.Y1 t) (fbAffine dat.DX0 dat.DX1 t):=by
  apply Matrix.ext
  intro w j
  change (Polynomial.C (dat.P0 w j)+Polynomial.X*Polynomial.C (dat.P1 w j)+
    Polynomial.X^2*Polynomial.C (dat.P2 w j)).eval t=_
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
  rcases j with ib|(ri|ij)
  · simp only [P0,P1,P2,fbRecordLeft,fbRecordRight,fbAffine,Matrix.add_apply]
    ring
  · simp only [P0,P1,P2,fbRecordLeft,fbRecordRight,fbAffine,Matrix.add_apply]
    ring
  · simp only [P0,P1,P2,fbRecordLeft,fbRecordRight,fbAffine,Matrix.add_apply]
    ring

theorem chart_zero_rad (dat:AD)
    (h0:∀ u l,(dat.F0*dat.M0) u (.inl l)=0)
    (h1:∀ u l,(dat.G*dat.M0+dat.F0*dat.M1) u (.inl l)=0):
    ∀u l,dat.chart.H u (.inl l)=0:=by
  intro u l
  rw [chart_H]
  change Polynomial.C ((dat.F0*dat.M0) u (.inl l))+
    Polynomial.X*Polynomial.C ((dat.G*dat.M0+dat.F0*dat.M1) u (.inl l))=0
  rw [h0,h1,map_zero,mul_zero,add_zero]

theorem chart_guard_zero (dat:AD)
    (hC:((dat.F0*dat.M0).submatrix id Sum.inr).det≠0):dat.chart.guard.eval 0≠0:=by
  have read:(dat.chart.H.submatrix id Sum.inr).map (Polynomial.evalRingHom 0)=
      (dat.F0*dat.M0).submatrix id Sum.inr:=by
    apply Matrix.ext
    intro i j
    change Polynomial.eval 0 (dat.chart.H i (.inr j))=_
    rw [chart_H]
    change (Polynomial.C ((dat.F0*dat.M0) i (.inr j))+
      Polynomial.X*Polynomial.C ((dat.G*dat.M0+dat.F0*dat.M1) i (.inr j))).eval 0=_
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,zero_mul,add_zero]
    rfl
  change (Polynomial.evalRingHom 0) (dat.chart.H.submatrix id Sum.inr).det≠0
  rw [RingHom.map_det,read]
  exact hC

end FBActualCurveData
end Coefficients
#print axioms FBActualCurveData.const_matrix_product
#print axioms FBActualCurveData.chart_H
#print axioms FBActualCurveData.chart_M_eval
#print axioms FBActualCurveData.chart_P_eval
#print axioms FBActualCurveData.chart_zero_rad
#print axioms FBActualCurveData.chart_guard_zero
end
end RectangularH3.PaperPencil
