import Mathlib

/-! Arithmetic kernels only; uncompiled research candidates. -/
namespace Erdos1052TwinMersenne

theorem prefix_gap_five_four :
    (98500608 : ℚ) / 78905125 < (5 / 4 : ℚ) * (959 / 960) := by
  norm_num

theorem prefix_gap_sixteen_thirteen :
    (25317121135214592 : ℚ) / 20661552361328125 < (16 / 13 : ℚ) * (959 / 960) := by
  norm_num

theorem second_leaf_gap_polynomial (x : ℚ) (hx : 64 ≤ x) :
    0 < 44*x^4 - 315*x^3 - 56*x^2 + 259*x - 21 := by
  let y := x - 64
  have hy : 0 ≤ y := by dsimp [y]; linarith
  calc
    0 < 44*y^4 + 10949*y^3 + 1020808*y^2 + 42259715*y + 655409323 := by positivity
    _ = 44*x^4 - 315*x^3 - 56*x^2 + 259*x - 21 := by dsimp [y]; ring

theorem large_step_gap_polynomial (x : ℚ) (hx : 1024 ≤ x) :
    0 < 704*x^5 - 287924*x^4 - 14021*x^3 + 274932*x^2 - 55111*x + 1029 := by
  let y := x - 1024
  have hy : 0 ≤ y := by dsimp [y]; linarith
  calc
    0 < 704*y^5 + 3316556*y^4 + 6202624315*y^3 + 5747638466036*y^2 + 2633613222791353*y + 476042981797980165 := by positivity
    _ = 704*x^5 - 287924*x^4 - 14021*x^3 + 274932*x^2 - 55111*x + 1029 := by dsimp [y]; ring

end Erdos1052TwinMersenne

#print axioms Erdos1052TwinMersenne.prefix_gap_five_four
#print axioms Erdos1052TwinMersenne.prefix_gap_sixteen_thirteen
#print axioms Erdos1052TwinMersenne.second_leaf_gap_polynomial
#print axioms Erdos1052TwinMersenne.large_step_gap_polynomial
