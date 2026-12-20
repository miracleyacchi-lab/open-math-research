import G29Fixed38OfExactTails
import G29ExactTemporalDet010
import G29ExactTemporalDet011
import G29ExactTemporalDet230
import G29ExactTemporalDet231
import G29ExactTemporalDet450
import G29ExactTemporalDet451
import G29ExactTemporalDet670
import G29ExactTemporalDet671
namespace RectangularH3.External.G29
open RectangularH3.Krylov Matrix Polynomial
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem grid_fixed_g29 : RectangularH3.GridSpan 25 47 75 608 :=
  grid_fixed_g29_of_exact_tails
    ⟨RectangularH3.Krylov.G29ExactTemporalDet010.exact_det,
     RectangularH3.Krylov.G29ExactTemporalDet011.exact_det,
     RectangularH3.Krylov.G29ExactTemporalDet230.exact_det,
     RectangularH3.Krylov.G29ExactTemporalDet231.exact_det,
     RectangularH3.Krylov.G29ExactTemporalDet450.exact_det,
     RectangularH3.Krylov.G29ExactTemporalDet451.exact_det,
     RectangularH3.Krylov.G29ExactTemporalDet670.exact_det,
     RectangularH3.Krylov.G29ExactTemporalDet671.exact_det⟩
#print axioms grid_fixed_g29
end
end RectangularH3.External.G29
