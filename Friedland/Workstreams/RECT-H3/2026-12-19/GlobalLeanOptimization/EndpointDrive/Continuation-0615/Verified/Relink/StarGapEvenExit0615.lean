import StarGapEvenCoreSeed0615
import StarGapEvenLocalSeed0615
import StarCrossRead0411
import FiveGapTwoEvenRank0615
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem gap_even_star_grid {n : ℕ} : GridSpan 5 (10+n*2) (12+n*2) (24+n*5) :=
  grid_of_star_seeds gap_evenP gap_even_core_seed gap_even_local_seed (crossFrom 10 12 24) (actual_cross_seed 10 12 24)

theorem gap_two_even_grid0615 {m : ℕ} (hm : 5≤m) :
    GridSpan 5 (2*m) (2*m+2) (expected 5 (2*m) (2*m+2)) := by
  rw [expected_five_gap_two_even0615 hm]
  have h := gap_even_star_grid (n:=m-5)
  convert h using 1 <;> omega

#print axioms gap_even_star_grid
#print axioms gap_two_even_grid0615
end
end RectangularH3.StarBlocks0338
