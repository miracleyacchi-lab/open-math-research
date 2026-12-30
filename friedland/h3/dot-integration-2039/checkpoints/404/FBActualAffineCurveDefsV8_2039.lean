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
local notation "AD" => FBActualCurveData (R:=R) (B:=B) e mark

def M0 (_dat:AD):Matrix W W ℂ :=
  fbFrameCoeff e (FBActualCurveData.X0 _dat) (FBActualCurveData.Y0 _dat) (FBActualCurveData.C0 _dat)
def M1 (_dat:AD):Matrix W W ℂ :=
  fbFrameCoeff e (FBActualCurveData.X1 _dat) (FBActualCurveData.Y0 _dat) 0+
    fbFrameCoeff e (FBActualCurveData.X0 _dat) (FBActualCurveData.Y1 _dat) 0
def M2 (_dat:AD):Matrix W W ℂ :=
  fbFrameCoeff e (FBActualCurveData.X1 _dat) (FBActualCurveData.Y1 _dat) 0
def P0 (_dat:AD):Matrix W J ℂ :=
  fbRecordLeft (R:=R) (B:=B) mark e (FBActualCurveData.X0 _dat) (FBActualCurveData.Y0 _dat) (FBActualCurveData.DY0 _dat)+
    fbRecordRight (R:=R) (B:=B) mark e (FBActualCurveData.Y0 _dat) (FBActualCurveData.DX0 _dat)
def P1 (_dat:AD):Matrix W J ℂ :=
  fbRecordLeft (R:=R) (B:=B) mark e (FBActualCurveData.X1 _dat) (FBActualCurveData.Y0 _dat) (FBActualCurveData.DY0 _dat)+
    fbRecordLeft (R:=R) (B:=B) mark e (FBActualCurveData.X0 _dat) (FBActualCurveData.Y1 _dat) (FBActualCurveData.DY1 _dat)+
    fbRecordRight (R:=R) (B:=B) mark e (FBActualCurveData.Y0 _dat) (FBActualCurveData.DX1 _dat)+
    fbRecordRight (R:=R) (B:=B) mark e (FBActualCurveData.Y1 _dat) (FBActualCurveData.DX0 _dat)
def P2 (_dat:AD):Matrix W J ℂ :=
  fbRecordLeft (R:=R) (B:=B) mark e (FBActualCurveData.X1 _dat) (FBActualCurveData.Y1 _dat) (FBActualCurveData.DY1 _dat)+
    fbRecordRight (R:=R) (B:=B) mark e (FBActualCurveData.Y1 _dat) (FBActualCurveData.DX1 _dat)

noncomputable def H (_dat:AD):Matrix E W (Polynomial ℂ):=
  (FBActualCurveData.F0 _dat).map (Polynomial.C:ℂ→+*Polynomial ℂ)*(M0 _dat).map (Polynomial.C:ℂ→+*Polynomial ℂ)+
  (Polynomial.X:Polynomial ℂ)•((FBActualCurveData.G _dat).map (Polynomial.C:ℂ→+*Polynomial ℂ)*(M0 _dat).map (Polynomial.C:ℂ→+*Polynomial ℂ)+
    (FBActualCurveData.F0 _dat).map (Polynomial.C:ℂ→+*Polynomial ℂ)*(M1 _dat).map (Polynomial.C:ℂ→+*Polynomial ℂ))
noncomputable def chart (_dat:AD):ActualFrameChart ℂ E W J :=
  ⟨M0 _dat,M1 _dat,M2 _dat,FBActualCurveData.F0 _dat,FBActualCurveData.G _dat,
    P0 _dat,P1 _dat,P2 _dat,((H _dat).submatrix id Sum.inr).det⟩
end FBActualCurveData
end Coefficients
end
end RectangularH3.PaperPencil
