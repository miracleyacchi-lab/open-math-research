import AllBands
import Win978

namespace RectangularH3.Unified269
open Backwards107 Backwards107.YearEnd Upper.Ridge
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 170000

theorem last979 : GridSpan 27 193 433 3466 := Fine.lastFC

theorem fullFC : Box193 (Charge101.unmetBox Unified93.fc) :=
  FC.box_of_last (fun h=>h.bad last979)

def three979 : Prop :=
  RootPortSecond198 (Charge101.unmet Unified93.second) ∧ Box193 Unified109.finiteA ∧
  Box193 (Charge101.unmetBox Unified93.fb)

theorem afterFC : four951 ↔ three979 :=
  ⟨fun t=>⟨t.1,t.2.1,t.2.2.1⟩,fun t=>⟨t.1,t.2.1,t.2.2,fullFC⟩⟩

theorem residual979 : residual ↔ three979 := residual951.trans afterFC

theorem exact979 (previous : H3Exact ↔ residual) : H3Exact ↔ three979 :=
  previous.trans residual979

theorem upstream979 (previous : H3Exact ↔ residual) : Verified950.H3 ↔ three979 :=
  exact979 previous

#print Box193
#print Unified93.fc
#print residual
#print three979
#check last979
#check fullFC
#check afterFC
#check residual979
#check exact979
#print axioms last979
#print axioms fullFC
#print axioms afterFC
#print axioms residual979
#print axioms exact979
#print axioms upstream979
end RectangularH3.Unified269
