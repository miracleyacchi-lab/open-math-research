import Mathlib.Data.Complex.Basic
import FBActualAffineCurveGoodV14_2039

/- Literal polynomial evaluations; separated from the raw original
   affine data definitions. Entrywise identities stop at the actual
   matrix entry, not polynomial-coefficient extensionality. -/
namespace RectangularH3.PaperPencil
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
set_option autoImplicit false

theorem FBActualCurveData.chart_P_eval {a b r : Nat} {K R B : Type} {e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)} {mark : K ↪ Fin r} :
    ∀ (dat:FBActualCurveData (R:=R) (B:=B) e mark) (t:ℂ),
    dat.chart.P.map (Polynomial.evalRingHom t)=
      fbRecordLeft (R:=R) (B:=B) mark e (fbAffine dat.X0 dat.X1 t) (fbAffine dat.Y0 dat.Y1 t) (fbAffine dat.DY0 dat.DY1 t)+
        fbRecordRight (R:=R) (B:=B) mark e (fbAffine dat.Y0 dat.Y1 t) (fbAffine dat.DX0 dat.DX1 t):=by
  intro dat t
  apply Matrix.ext
  intro w j
  change (Polynomial.C (dat.P0 w j)+Polynomial.X*Polynomial.C (dat.P1 w j)+
    Polynomial.X^2*Polynomial.C (dat.P2 w j)).eval t=_
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
  rcases j with ib|(ri|ij)
  · let x0 := dat.X0 (mark ib.1) (e.symm w).1
    let x1 := dat.X1 (mark ib.1) (e.symm w).1
    let y0 := dat.Y0 (mark ib.1) (e.symm w).2
    let y1 := dat.Y1 (mark ib.1) (e.symm w).2
    let dx0 := dat.DX0 (Sum.inl ib : HighRealRows2227 K R B) (e.symm w).1
    let dx1 := dat.DX1 (Sum.inl ib : HighRealRows2227 K R B) (e.symm w).1
    let dy0 := dat.DY0 (Sum.inl ib : HighRealRows2227 K R B) (e.symm w).2
    let dy1 := dat.DY1 (Sum.inl ib : HighRealRows2227 K R B) (e.symm w).2
    change (x0*dy0+dx0*y0)+t*(x1*dy0+x0*dy1+dx1*y0+dx0*y1)+t^2*(x1*dy1+dx1*y1)=
      (x0+t*x1)*(dy0+t*dy1)+(dx0+t*dx1)*(y0+t*y1)
    ring
  · let x0 := dat.X0 (mark ri.2) (e.symm w).1
    let x1 := dat.X1 (mark ri.2) (e.symm w).1
    let y0 := dat.Y0 (mark ri.2) (e.symm w).2
    let y1 := dat.Y1 (mark ri.2) (e.symm w).2
    let dx0 := dat.DX0 (Sum.inr (Sum.inl ri) : HighRealRows2227 K R B) (e.symm w).1
    let dx1 := dat.DX1 (Sum.inr (Sum.inl ri) : HighRealRows2227 K R B) (e.symm w).1
    let dy0 := dat.DY0 (Sum.inr (Sum.inl ri) : HighRealRows2227 K R B) (e.symm w).2
    let dy1 := dat.DY1 (Sum.inr (Sum.inl ri) : HighRealRows2227 K R B) (e.symm w).2
    change (x0*dy0+dx0*y0)+t*(x1*dy0+x0*dy1+dx1*y0+dx0*y1)+t^2*(x1*dy1+dx1*y1)=
      (x0+t*x1)*(dy0+t*dy1)+(dx0+t*dx1)*(y0+t*y1)
    ring
  · let x0 := dat.X0 (mark ij.val.1) (e.symm w).1
    let x1 := dat.X1 (mark ij.val.1) (e.symm w).1
    let y0 := dat.Y0 (mark ij.val.2) (e.symm w).2
    let y1 := dat.Y1 (mark ij.val.2) (e.symm w).2
    change (x0*y0+0)+t*(x1*y0+x0*y1+0+0)+t^2*(x1*y1+0)=(x0+t*x1)*(y0+t*y1)+0
    ring

#check @FBActualCurveData.chart_P_eval
#print axioms FBActualCurveData.chart_P_eval
end RectangularH3.PaperPencil
