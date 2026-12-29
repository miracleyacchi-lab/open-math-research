import Remainder269
namespace RectangularH3.Unified269
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 170000

def four951 : Prop :=
  RootPortSecond198 (Charge101.unmet Unified93.second) ∧ Box193 Unified109.finiteA ∧
  Box193 (Charge101.unmetBox Unified93.fb) ∧ Box193 (Charge101.unmetBox Unified93.fc)

theorem fullFourth951 : RootPortFourth198 fourth := fourth949 fourth

theorem residual951 : residual ↔ four951 := by
  exact dropFourth949 (P:=fourth)

theorem exact951 (previous : H3Exact ↔ residual) : H3Exact ↔ four951 :=
  previous.trans residual951

theorem upstream951 (previous : H3Exact ↔ residual) : Verified950.H3 ↔ four951 :=
  exact951 previous

#print RootPortSecond198
#print Box193
#print W193
#print Q193
#print residual
#print four951
#check fullFourth951
#check residual951
#check exact951
#print axioms fullFourth951
#print axioms residual951
#print axioms exact951
#print axioms upstream951
end RectangularH3.Unified269
