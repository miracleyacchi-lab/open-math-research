import StarGapTwoCoreSeed0534
import StarGapTwoLocalSeed0534
import StarCrossRead0411
import FiveGapTwoRank0534
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem gap_two_star_grid {n : ℕ} : GridSpan 5 (5+n*2) (7+n*2) (12+n*5) :=
  grid_of_star_seeds gap_twoP gap_two_core_seed gap_two_local_seed (crossFrom 5 7 12) (actual_cross_seed 5 7 12)

theorem gap_two_odd_grid {m : ℕ} (hm : 2≤m) :
    GridSpan 5 (2*m+1) (2*m+3) (expected 5 (2*m+1) (2*m+3)) := by
  rw [expected_five_gap_two_odd0534 hm]
  have h := gap_two_star_grid (n:=m-2)
  convert h using 1 <;> omega

#print axioms gap_two_star_grid
#print axioms gap_two_odd_grid
end
end RectangularH3.StarBlocks0338
