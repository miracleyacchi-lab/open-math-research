import FBRationalCurveDensityV4
import FBRationalFrameCurveV6
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Connect the exact frame numerator identity to the already accepted
   algebraic density theorem. The extra polynomial guard is the true
   complement determinant (and any exact chart factors). Every actual
   rational record is separately required to belong to the physical set. -/
namespace RectangularH3.FBOriginalV24
open Matrix
variable {K I N J : Type*} [Field K] [Infinite K] [Fintype N] [DecidableEq N]

structure ActualFrameChart (K I N J:Type*) [Field K] where
  M0 : Matrix N N K
  M1 : Matrix N N K
  M2 : Matrix N N K
  F0 : Matrix I N K
  G : Matrix I N K
  P0 : Matrix N J K
  P1 : Matrix N J K
  P2 : Matrix N J K
  guard : Polynomial K

noncomputable def ActualFrameChart.M (C:ActualFrameChart K I N J):Matrix N N (Polynomial K):=
  C.M0.map (Polynomial.C : K→+*Polynomial K)+(Polynomial.X : Polynomial K)•C.M1.map (Polynomial.C : K→+*Polynomial K)+(Polynomial.X : Polynomial K)^2•C.M2.map (Polynomial.C : K→+*Polynomial K)
noncomputable def ActualFrameChart.H (C:ActualFrameChart K I N J):Matrix I N (Polynomial K):=
  C.F0.map (Polynomial.C : K→+*Polynomial K)*C.M0.map (Polynomial.C : K→+*Polynomial K)+
    (Polynomial.X : Polynomial K)•(C.G.map (Polynomial.C : K→+*Polynomial K)*C.M0.map (Polynomial.C : K→+*Polynomial K)+C.F0.map (Polynomial.C : K→+*Polynomial K)*C.M1.map (Polynomial.C : K→+*Polynomial K))
noncomputable def ActualFrameChart.P (C:ActualFrameChart K I N J):Matrix N J (Polynomial K):=
  C.P0.map (Polynomial.C : K→+*Polynomial K)+(Polynomial.X : Polynomial K)•C.P1.map (Polynomial.C : K→+*Polynomial K)+(Polynomial.X : Polynomial K)^2•C.P2.map (Polynomial.C : K→+*Polynomial K)
noncomputable def ActualFrameChart.den (C:ActualFrameChart K I N J):Polynomial K:=C.M.det
noncomputable def ActualFrameChart.numerator (C:ActualFrameChart K I N J):Matrix I J (Polynomial K):=
  C.H*C.M.adjugate*C.P


end RectangularH3.FBOriginalV24
