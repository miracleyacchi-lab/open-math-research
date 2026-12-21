import Case3aD9Actual1015
import Case3aD9Color0Cert1015
import Case3aD9Color1Cert1015
import Case3aD9Color2Cert1015
import Case3aD9Color3Cert1015
import Case3aD9Color4Cert1015
import Case3aD9Color5Cert1015
import Case3aD9Color6Cert1015
import Case3aD9Color7Cert1015
import Case3aD9Color8Cert1015
import Case3aD9Color9Cert1015

namespace RectangularH3.Case3aD9

theorem all_scaled_injective_1031 (g : G) : Function.Injective (scaled g).mulVec := by
  fin_cases g
  · exact scaled_injective0
  · exact scaled_injective1
  · exact scaled_injective2
  · exact scaled_injective3
  · exact scaled_injective4
  · exact scaled_injective5
  · exact scaled_injective6
  · exact scaled_injective7
  · exact scaled_injective8
  · exact scaled_injective9

theorem grid_13_40_391_1015 : GridSpan 13 40 391 460 :=
  grid_13_40_391_of_scaled_1015 all_scaled_injective_1031

#print axioms all_scaled_injective_1031
#print axioms grid_13_40_391_1015
end RectangularH3.Case3aD9
