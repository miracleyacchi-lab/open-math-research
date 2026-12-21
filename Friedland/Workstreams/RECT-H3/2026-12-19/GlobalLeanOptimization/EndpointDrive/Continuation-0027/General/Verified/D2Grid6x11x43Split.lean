import QuotientSound
import D2Binary61143Old0005
import D2Binary61143Parts0005
import D2Binary61143Mix0005
import D2Binary61143Proj0005

namespace RectangularH3.Four
open QuotientBinary
-- Exact fixed-point theorem body from OddException, without its unrelated
-- all-odd-axis dispatcher. Pending current strict / independent checks.
theorem grid_6_11_43 : GridSpan 6 11 43 (expected 6 11 43) :=
  grid_of_factored_mix (D := Q6_11_43_red) (M := Q6_11_43_merged)
    (a := 6) (b := 11) (c := 43) (e := 17) (r := 49)
    (by decide) Q6_11_43_old Q6_11_43_parts Q6_11_43_mix Q6_11_43_proj

#print axioms grid_6_11_43
end RectangularH3.Four
