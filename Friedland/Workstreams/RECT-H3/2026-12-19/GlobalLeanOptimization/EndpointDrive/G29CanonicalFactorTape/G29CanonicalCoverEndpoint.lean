import G29CommonFactorEndpoint
import G29CanonicalTapes
import G29OrdinaryAllVerified

namespace RectangularH3.External.G29
noncomputable section
open scoped Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 16000

/-- This is the last interface: supply every physical coordinate using
the two globally fixed factor tapes. The verified ordinary kernels,
2×2 block and finite-field lift are already in the endpoint. -/
theorem block01_surj_of_canonical_cover
    (h : ∀ (k : Fin 2) (i j : Fin 1103),
      LeadingTileCorrect k (canonicalLeadingFactors k) i j) :
    Function.Surjective
      (RectangularH3.Packet.wideBlock classify (0 : Fin 38) rows01 rawX01 rawY01).mulVec :=
  block01_surj_from_leading_only
    (fun k => leading_injective_of_tiles k (canonicalLeadingFactors k) (h k))

#print axioms block01_surj_of_canonical_cover
end
end RectangularH3.External.G29
