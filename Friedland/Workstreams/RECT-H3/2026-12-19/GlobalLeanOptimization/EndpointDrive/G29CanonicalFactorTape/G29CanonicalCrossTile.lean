import G29CommonFactorTiles
import G29CanonicalTapes
import G29CanonicalTapeCrossReceipt
import G29RowTile0A1050B92M4N16Final

namespace RectangularH3.External.G29
noncomputable section
open scoped Matrix BigOperators
open Multi0A1050B92M4N16
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem canonical_cross_tile (i : Fin 4) (j : Fin 16) :
    LeadingTileCorrect 0 (canonicalLeadingFactors 0) (ri i) (cj j) := by
  have hL : (canonicalLeadingFactors 0).lowerRow (ri i) = ltape i :=
    canonical_cross_lower i
  have hU : (canonicalLeadingFactors 0).upperCol (cj j) = utape j :=
    canonical_cross_upper j
  apply leading_tile_of_raw_factor_eq
  · rw [hL]
    exact (canonical_cross_L_support i).1
  · unfold PackedLeadingFactors.L
    rw [hL]
    exact (canonical_cross_L_support i).2
  · rw [hU]
    exact (canonical_cross_U_support j).1
  · unfold PackedLeadingFactors.U
    rw [hU]
    exact (canonical_cross_U_support j).2
  · simp only [PackedLeadingFactors.L, PackedLeadingFactors.U, hL, hU]
    exact physical i j

#print axioms canonical_cross_tile
end
end RectangularH3.External.G29
