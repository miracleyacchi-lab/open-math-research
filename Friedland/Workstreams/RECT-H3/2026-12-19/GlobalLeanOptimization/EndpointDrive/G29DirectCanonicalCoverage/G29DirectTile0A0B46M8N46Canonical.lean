import G29DirectTile0A0B46M8N46Final
import G29CanonicalTapes
import G29CommonFactorTiles
namespace RectangularH3.External.G29.Direct0A0B46M8N46
noncomputable section
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 12000

open scoped Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem covered (i : Fin 8) (j : Fin 46) :
    LeadingTileCorrect 0 (canonicalLeadingFactors 0) (ri i) (cj j) := by
  have hL : (canonicalLeadingFactors 0).lowerRow (ri i) = ltape i := by rfl
  have hU : (canonicalLeadingFactors 0).upperCol (cj j) = utape j := by rfl
  apply leading_tile_of_raw_factor_eq
  · rw [hL]
    exact (lowerSupport i).1
  · unfold PackedLeadingFactors.L
    rw [hL]
    exact (lowerSupport i).2
  · rw [hU]
    exact (upperSupport j).1
  · unfold PackedLeadingFactors.U
    rw [hU]
    exact (upperSupport j).2
  · simp only [PackedLeadingFactors.L, PackedLeadingFactors.U, hL, hU]
    exact physical i j
#print axioms covered
end
end RectangularH3.External.G29.Direct0A0B46M8N46
