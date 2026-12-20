import G29CommonFactorTiles
import G29CanonicalTapes
import G29CanonicalTapeLateReceipt
import G29RowTile1A1090B1012M8N46Final

namespace RectangularH3.External.G29
noncomputable section
open scoped Matrix BigOperators
open Multi1A1090B1012M8N46
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

theorem canonical_late_tile (i : Fin 8) (j : Fin 46) :
    LeadingTileCorrect 1 (canonicalLeadingFactors 1) (ri i) (cj j) := by
  have hL : (canonicalLeadingFactors 1).lowerRow (ri i) = ltape i :=
    canonical_late_lower i
  have hU : (canonicalLeadingFactors 1).upperCol (cj j) = utape j :=
    canonical_late_upper j
  apply leading_tile_of_raw_factor_eq
  · rw [hL]
    exact (canonical_late_L_support i).1
  · unfold PackedLeadingFactors.L
    rw [hL]
    exact (canonical_late_L_support i).2
  · rw [hU]
    exact (canonical_late_U_support j).1
  · unfold PackedLeadingFactors.U
    rw [hU]
    exact (canonical_late_U_support j).2
  · simp only [PackedLeadingFactors.L, PackedLeadingFactors.U, hL, hU]
    exact physical i j

#print axioms canonical_late_tile
end
end RectangularH3.External.G29
