import ThirdG8ActualAffineMargin0203
import ThirdG8ActualFlatMargin0134

namespace RectangularH3.ThirdG9

/-- Complete-block cost divided by the actual number of possible
directed stars. For rank r>0 it is nonnegative. -/
def g8StarSlope0203 (m r : ℕ) : ℚ :=
  (g8RectQ2342 m r - m) / g8TailWeight2342 m

private theorem g8_rect_ge_diagonal0203 (m r : ℤ) (hm : 1≤m) (hr : 1≤r) :
    m ≤ g8RectangleCost2342 m r := by
  unfold g8RectangleCost2342
  have hR : max 0 (m-(r+1)/2) ≤ m-1 := max_le (by omega) (by omega)
  have hL : max 0 (m-r/2) ≤ m := max_le (by omega) (by omega)
  have h := mul_le_mul hL hR (le_max_left _ _) (by omega : 0≤m)
  nlinarith only [h]

/-- Exact partial-star formula with the true complete cost and exact
star mass. This works on the actual ordered block of G7 labels and
does not assert that the combinatorial minimum is geometrically
attained. -/
theorem g8_partial_star_dp_margin0203 (s : List Bool) (r : ℕ)
    (hLen : 2≤s.length) (hR : 0<r) :
    (s.length:ℚ)+g8StarSlope0203 s.length r*g8OneWayStarMass0203 s ≤
      (g8RankDP0027 s r:ℚ) := by
  let m := s.length
  let θ := g8StarSlope0203 m r
  have hm : (2:ℚ) ≤ m := by exact_mod_cast hLen
  have hT : 0 < g8TailWeight2342 m := by
    unfold g8TailWeight2342
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hrect : (m:ℚ) ≤ g8RectQ2342 m r := by
    exact_mod_cast g8_rect_ge_diagonal0203 m r (by omega) (by omega)
  have hθ : 0≤θ := div_nonneg (sub_nonneg.mpr hrect) hT.le
  have hprod : θ*g8TailWeight2342 m = g8RectQ2342 m r-m := by
    unfold θ g8StarSlope0203
    exact div_mul_cancel₀ _ hT.ne'
  have hmin : g8MinCost2342 m r θ = (m:ℚ) := by
    rw [g8MinCost2342,if_pos (show (0:ℤ)<r by omega)]
    push_cast
    rw [hprod]
    have hh : g8RectQ2342 m r-(g8RectQ2342 m r-m)=(m:ℚ) := by ring
    rw [hh,min_self]
  have h := g8_actual_affine_dp0203 s r θ hθ
  change g8MinCost2342 m r θ ≤ (g8RankDP0027 s r:ℚ)-θ*g8OneWayStarMass0203 s at h
  rw [hmin] at h
  exact le_sub_iff_add_le.mp h

#print axioms g8_partial_star_dp_margin0203
end RectangularH3.ThirdG9
