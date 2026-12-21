import Case3aD7Actual1031
import Case3aD7Color0Cert1031
import Case3aD7Color1Cert1031
import Case3aD7Color2Cert1031
import Case3aD7Color3Cert1031
import Case3aD7Color4Cert1031
import Case3aD7Color5Cert1031
import Case3aD7Color6Cert1031
import Case3aD7Color7Cert1031

namespace RectangularH3.Case3aD7

theorem all_scaled_injective_1031 : ∀ g : G, Function.Injective (scaled g).mulVec := by
  intro g
  fin_cases g <;> first
    | exact scaled_injective0 | exact scaled_injective1
    | exact scaled_injective2 | exact scaled_injective3
    | exact scaled_injective4 | exact scaled_injective5
    | exact scaled_injective6 | exact scaled_injective7

theorem grid_13_36_360_1031 : GridSpan 13 36 360 414 :=
  grid_13_36_360_of_scaled_1031 all_scaled_injective_1031

#print axioms grid_13_36_360_1031
end RectangularH3.Case3aD7
