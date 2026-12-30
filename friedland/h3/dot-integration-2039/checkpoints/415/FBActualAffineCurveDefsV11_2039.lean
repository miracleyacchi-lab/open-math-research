import Mathlib.Data.Complex.Basic

import FBActualAffineFlatDiagV10_2039

namespace RectangularH3.PaperPencil

open Matrix RectangularH3.FBOriginalV24

open scoped BigOperators

set_option autoImplicit false

noncomputable def FBActualCurveData.M0 {a b r : Nat} {K R B : Type} {e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)} {mark : K ↪ Fin r} : FBActualCurveData (R:=R) (B:=B) e mark → Matrix (Fin r ⊕ Fin (a*b-r)) (Fin r ⊕ Fin (a*b-r)) ℂ :=
  fun d =>
    fbDiagM0 d

noncomputable def FBActualCurveData.M1 {a b r : Nat} {K R B : Type} {e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)} {mark : K ↪ Fin r} : FBActualCurveData (R:=R) (B:=B) e mark → Matrix (Fin r ⊕ Fin (a*b-r)) (Fin r ⊕ Fin (a*b-r)) ℂ :=
  fun d =>
    fbFrameCoeff e (FBActualCurveData.X1 d) (FBActualCurveData.Y0 d) 0+
        fbFrameCoeff e (FBActualCurveData.X0 d) (FBActualCurveData.Y1 d) 0

noncomputable def FBActualCurveData.M2 {a b r : Nat} {K R B : Type} {e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)} {mark : K ↪ Fin r} : FBActualCurveData (R:=R) (B:=B) e mark → Matrix (Fin r ⊕ Fin (a*b-r)) (Fin r ⊕ Fin (a*b-r)) ℂ :=
  fun d =>
    fbFrameCoeff e (FBActualCurveData.X1 d) (FBActualCurveData.Y1 d) 0

noncomputable def FBActualCurveData.P0 {a b r : Nat} {K R B : Type} {e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)} {mark : K ↪ Fin r} : FBActualCurveData (R:=R) (B:=B) e mark → Matrix (Fin r ⊕ Fin (a*b-r)) (HighRealRows2227 K R B) ℂ :=
  fun d =>
    fbRecordLeft (R:=R) (B:=B) mark e (FBActualCurveData.X0 d) (FBActualCurveData.Y0 d) (FBActualCurveData.DY0 d)+
        fbRecordRight (R:=R) (B:=B) mark e (FBActualCurveData.Y0 d) (FBActualCurveData.DX0 d)

noncomputable def FBActualCurveData.P1 {a b r : Nat} {K R B : Type} {e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)} {mark : K ↪ Fin r} : FBActualCurveData (R:=R) (B:=B) e mark → Matrix (Fin r ⊕ Fin (a*b-r)) (HighRealRows2227 K R B) ℂ :=
  fun d =>
    fbRecordLeft (R:=R) (B:=B) mark e (FBActualCurveData.X1 d) (FBActualCurveData.Y0 d) (FBActualCurveData.DY0 d)+
        fbRecordLeft (R:=R) (B:=B) mark e (FBActualCurveData.X0 d) (FBActualCurveData.Y1 d) (FBActualCurveData.DY1 d)+
        fbRecordRight (R:=R) (B:=B) mark e (FBActualCurveData.Y0 d) (FBActualCurveData.DX1 d)+
        fbRecordRight (R:=R) (B:=B) mark e (FBActualCurveData.Y1 d) (FBActualCurveData.DX0 d)

noncomputable def FBActualCurveData.P2 {a b r : Nat} {K R B : Type} {e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)} {mark : K ↪ Fin r} : FBActualCurveData (R:=R) (B:=B) e mark → Matrix (Fin r ⊕ Fin (a*b-r)) (HighRealRows2227 K R B) ℂ :=
  fun d =>
    fbRecordLeft (R:=R) (B:=B) mark e (FBActualCurveData.X1 d) (FBActualCurveData.Y1 d) (FBActualCurveData.DY1 d)+
        fbRecordRight (R:=R) (B:=B) mark e (FBActualCurveData.Y1 d) (FBActualCurveData.DX1 d)

noncomputable def FBActualCurveData.H {a b r : Nat} {K R B : Type} {e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)} {mark : K ↪ Fin r} : FBActualCurveData (R:=R) (B:=B) e mark → Matrix (Fin (a*b-r)) (Fin r ⊕ Fin (a*b-r)) (Polynomial ℂ) :=
  fun d =>
    (FBActualCurveData.F0 d).map (Polynomial.C:ℂ→+*Polynomial ℂ)*(FBActualCurveData.M0 d).map (Polynomial.C:ℂ→+*Polynomial ℂ)+
      (Polynomial.X:Polynomial ℂ)•((FBActualCurveData.G d).map (Polynomial.C:ℂ→+*Polynomial ℂ)*(FBActualCurveData.M0 d).map (Polynomial.C:ℂ→+*Polynomial ℂ)+
        (FBActualCurveData.F0 d).map (Polynomial.C:ℂ→+*Polynomial ℂ)*(FBActualCurveData.M1 d).map (Polynomial.C:ℂ→+*Polynomial ℂ))

noncomputable def FBActualCurveData.chart {a b r : Nat} {K R B : Type} {e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)} {mark : K ↪ Fin r} : FBActualCurveData (R:=R) (B:=B) e mark → ActualFrameChart ℂ (Fin (a*b-r)) (Fin r ⊕ Fin (a*b-r)) (HighRealRows2227 K R B) :=
  fun d =>
    ⟨FBActualCurveData.M0 d,FBActualCurveData.M1 d,FBActualCurveData.M2 d,FBActualCurveData.F0 d,FBActualCurveData.G d,
        FBActualCurveData.P0 d,FBActualCurveData.P1 d,FBActualCurveData.P2 d,((FBActualCurveData.H d).submatrix id Sum.inr).det⟩

#check @FBActualCurveData.M0

#print axioms FBActualCurveData.M0

#check @FBActualCurveData.M1

#print axioms FBActualCurveData.M1

#check @FBActualCurveData.M2

#print axioms FBActualCurveData.M2

#check @FBActualCurveData.P0

#print axioms FBActualCurveData.P0

#check @FBActualCurveData.P1

#print axioms FBActualCurveData.P1

#check @FBActualCurveData.P2

#print axioms FBActualCurveData.P2

#check @FBActualCurveData.H

#print axioms FBActualCurveData.H

#check @FBActualCurveData.chart

#print axioms FBActualCurveData.chart

end RectangularH3.PaperPencil
