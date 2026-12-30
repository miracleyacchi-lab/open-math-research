import Mathlib.Data.Complex.Basic
import FBActualAffineCurveDefsV8_2039
namespace RectangularH3.PaperPencil
open Matrix
set_option autoImplicit false
#check @FBActualCurveData.X0
#check @FBActualCurveData.Y0
#check @FBActualCurveData.C0
#check @fbFrameCoeff
noncomputable def fbDiagM0 {a b r : Nat} {K R B : Type}
    {e : Fin a × Fin b ≃ Fin r ⊕ Fin (a*b-r)} {mark : K ↪ Fin r} :
    FBActualCurveData (R:=R) (B:=B) e mark → Matrix (Fin r ⊕ Fin (a*b-r)) (Fin r ⊕ Fin (a*b-r)) ℂ :=
  fun d => fbFrameCoeff e d.X0 d.Y0 d.C0
#check @fbDiagM0
#print axioms fbDiagM0
end RectangularH3.PaperPencil
