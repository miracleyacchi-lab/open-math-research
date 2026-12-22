import StarEvenCoreSeed0450
import StarEvenLocalSeed0450
import StarCrossRead0411
import FiveBottomRank0338
namespace RectangularH3.StarBlocks0338
open Matrix Packed5 SparseTangentPacked2033
noncomputable section

theorem even_star_grid {n : ℕ} : GridSpan 5 (8+n*2) (9+n*2) (18+n*5) :=
  grid_of_star_seeds evenP even_core_seed even_local_seed (crossFrom 8 9 18) (actual_cross_seed 8 9 18)

theorem even_five_bottom_grid {m : ℕ} (hm : 5≤m) : GridSpan 5 (2*m) (2*m+1) (expected 5 (2*m) (2*m+1)) := by
  rw [expected_five_bottom_even0338 hm]
  have h := even_star_grid (n:=m-4)
  convert h using 1 <;> omega

#print axioms even_star_grid
#print axioms even_five_bottom_grid
end
end RectangularH3.StarBlocks0338
