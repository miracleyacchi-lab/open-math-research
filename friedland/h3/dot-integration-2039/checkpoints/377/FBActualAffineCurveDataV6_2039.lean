import FBActualOrbitChartMemV10_2039

/- Source candidate: remove the abstract physical chart membership
   premise by constructing the literal affine factor/direction curves and
   polynomial frame coefficients.  The ONLY remaining inputs are the
   actual common base frame and the local-solve derivative equations. -/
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

def fbAffine {I T:Type} (A B:I→T→ℂ) (t:ℂ) : I→T→ℂ := fun i j=>A i j+t*B i j

/-- Column indexed by a true radial label or a fixed genuine complement
    column. Coordinate reindexing is applied once, uniformly. -/
def fbFrameCoeff (e:U≃W) (X:Fin r→Fin a→ℂ) (Y:Fin r→Fin b→ℂ)
    (C:Matrix W E ℂ) : Matrix W W ℂ :=
  fun w z=>match z with
  | .inl l=>X l (e.symm w).1*Y l (e.symm w).2
  | .inr j=>C w j

/-- Left arm on the true owned row, or the exact shared marked cross.
    The shared cross is included here ONCE; the right term is zero there. -/
def fbRecordLeft (mark:K↪Fin r) (e:U≃W) (X:Fin r→Fin a→ℂ) (Y:Fin r→Fin b→ℂ)
    (dy:J→Fin b→ℂ) : Matrix W J ℂ :=
  fun w j=>match j with
  | .inl ib=>X (mark ib.1) (e.symm w).1*dy j (e.symm w).2
  | .inr (.inl ri)=>X (mark ri.2) (e.symm w).1*dy j (e.symm w).2
  | .inr (.inr ij)=>X (mark ij.val.1) (e.symm w).1*Y (mark ij.val.2) (e.symm w).2

def fbRecordRight (mark:K↪Fin r) (e:U≃W) (Y:Fin r→Fin b→ℂ)
    (dx:J→Fin a→ℂ) : Matrix W J ℂ :=
  fun w j=>match j with
  | .inl ib=>dx j (e.symm w).1*Y (mark ib.1) (e.symm w).2
  | .inr (.inl ri)=>dx j (e.symm w).1*Y (mark ri.2) (e.symm w).2
  | .inr (.inr _)=>0

structure FBActualCurveData (e:U≃W) (mark:K↪Fin r) where
  X0 : Fin r→Fin a→ℂ
  X1 : Fin r→Fin a→ℂ
  Y0 : Fin r→Fin b→ℂ
  Y1 : Fin r→Fin b→ℂ
  DX0 : J→Fin a→ℂ
  DX1 : J→Fin a→ℂ
  DY0 : J→Fin b→ℂ
  DY1 : J→Fin b→ℂ
  C0 : Matrix W E ℂ
  F0 : Matrix E W ℂ
  G : Matrix E W ℂ

namespace FBActualCurveData
variable {e:U≃W} {mark:K↪Fin r}

def M0 (D:FBActualCurveData e mark):Matrix W W ℂ := fbFrameCoeff e D.X0 D.Y0 D.C0
def M1 (D:FBActualCurveData e mark):Matrix W W ℂ := fbFrameCoeff e D.X1 D.Y0 0+fbFrameCoeff e D.X0 D.Y1 0
def M2 (D:FBActualCurveData e mark):Matrix W W ℂ := fbFrameCoeff e D.X1 D.Y1 0
def P0 (D:FBActualCurveData e mark):Matrix W J ℂ := fbRecordLeft mark e D.X0 D.Y0 D.DY0+fbRecordRight mark e D.Y0 D.DX0
def P1 (D:FBActualCurveData e mark):Matrix W J ℂ :=
  fbRecordLeft mark e D.X1 D.Y0 D.DY0+fbRecordLeft mark e D.X0 D.Y1 D.DY1+
    fbRecordRight mark e D.Y0 D.DX1+fbRecordRight mark e D.Y1 D.DX0
def P2 (D:FBActualCurveData e mark):Matrix W J ℂ := fbRecordLeft mark e D.X1 D.Y1 D.DY1+fbRecordRight mark e D.Y1 D.DX1

noncomputable def H (D:FBActualCurveData e mark):Matrix E W (Polynomial ℂ):=
  D.F0.map (Polynomial.C : ℂ→+*Polynomial ℂ)*D.M0.map (Polynomial.C : ℂ→+*Polynomial ℂ)+
  (Polynomial.X:Polynomial ℂ)•(D.G.map (Polynomial.C : ℂ→+*Polynomial ℂ)*D.M0.map (Polynomial.C : ℂ→+*Polynomial ℂ)+D.F0.map (Polynomial.C : ℂ→+*Polynomial ℂ)*D.M1.map (Polynomial.C : ℂ→+*Polynomial ℂ))
noncomputable def chart (D:FBActualCurveData e mark):ActualFrameChart ℂ E W J :=
  ⟨D.M0,D.M1,D.M2,D.F0,D.G,D.P0,D.P1,D.P2,(D.H.submatrix id Sum.inr).det⟩

/-- Exact evaluation of a polynomial product of two constant matrices. -/
theorem const_matrix_product {I N O:Type*} [Fintype N] (A:Matrix I N ℂ) (B:Matrix N O ℂ) :
    A.map (Polynomial.C : ℂ→+*Polynomial ℂ)*B.map (Polynomial.C : ℂ→+*Polynomial ℂ)=(A*B).map (Polynomial.C : ℂ→+*Polynomial ℂ) := by
  ext i j
  change (∑ n:N,Polynomial.C (A i n)*Polynomial.C (B n j))=Polynomial.C (∑ n:N,A i n*B n j)
  rw [map_sum]
  simp only [map_mul]

theorem chart_H (D:FBActualCurveData e mark):
    D.chart.H=(D.F0*D.M0).map (Polynomial.C : ℂ→+*Polynomial ℂ)+(Polynomial.X:Polynomial ℂ)•((D.G*D.M0+D.F0*D.M1).map (Polynomial.C : ℂ→+*Polynomial ℂ)) := by
  ext i j
  change (D.H i j)=_
  simp only [H,const_matrix_product,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply]
  rw [map_add]
  rfl

/-- The fixed complement and actual affine radial product columns are
    exactly the evaluation of the quadratic moving frame. -/
theorem chart_M_eval (D:FBActualCurveData e mark) (t:ℂ) :
    D.chart.M.map (Polynomial.evalRingHom t)=fbFrameCoeff e (fbAffine D.X0 D.X1 t) (fbAffine D.Y0 D.Y1 t) D.C0 := by
  ext w z
  rcases z with l|j
  · simp [chart,ActualFrameChart.M,M0,M1,M2,fbFrameCoeff,fbAffine,Matrix.smul_apply,smul_eq_mul]
    <;> ring
  · simp [chart,ActualFrameChart.M,M0,M1,M2,fbFrameCoeff,Matrix.smul_apply,smul_eq_mul]

/-- The original private arm plus exact shared crossing formula is
    literally the evaluation of its quadratic record polynomial. -/
theorem chart_P_eval (D:FBActualCurveData e mark) (t:ℂ) :
    D.chart.P.map (Polynomial.evalRingHom t)=
      fbRecordLeft mark e (fbAffine D.X0 D.X1 t) (fbAffine D.Y0 D.Y1 t) (fbAffine D.DY0 D.DY1 t)+
        fbRecordRight mark e (fbAffine D.Y0 D.Y1 t) (fbAffine D.DX0 D.DX1 t) := by
  ext w j
  rcases j with ib|(ri|ij) <;> simp [chart,ActualFrameChart.P,P0,P1,P2,fbRecordLeft,fbRecordRight,
    fbAffine,Matrix.smul_apply,smul_eq_mul] <;> ring

/-- Literal zero output and first-order radial equations make H(t)
    identically zero on every actual radial column. -/
theorem chart_zero_rad (D:FBActualCurveData e mark)
    (h0:∀ u l,(D.F0*D.M0) u (.inl l)=0)
    (h1:∀ u l,(D.G*D.M0+D.F0*D.M1) u (.inl l)=0) :
    ∀u l,D.chart.H u (.inl l)=0 := by
  intro u l
  rw [chart_H]
  simp [h0,h1]

theorem chart_guard_zero (D:FBActualCurveData e mark)
    (hC:((D.F0*D.M0).submatrix id Sum.inr).det≠0) : D.chart.guard.eval 0≠0 := by
  have read : (D.chart.H.submatrix id Sum.inr).map (Polynomial.evalRingHom 0)=
      (D.F0*D.M0).submatrix id Sum.inr := by
    ext i j
    change (Polynomial.evalRingHom 0) (D.chart.H i (.inr j))=_
    rw [chart_H]
    simp [Matrix.smul_apply,smul_eq_mul]
  change (Polynomial.evalRingHom 0) (D.chart.H.submatrix id Sum.inr).det≠0
  rw [RingHom.map_det,read]
  exact hC

end FBActualCurveData
end Coefficients
#print axioms FBActualCurveData.chart_M_eval
#print axioms FBActualCurveData.chart_P_eval
#print axioms FBActualCurveData.chart_zero_rad
#print axioms FBActualCurveData.chart_guard_zero
end
end RectangularH3.PaperPencil
