import ThirdG8RankRoute0005

namespace RectangularH3.ThirdG9

theorem g8_rectangle_rank_monotone0005 (m k l : ℤ) (h : k ≤ l) :
    g8RectangleCost2342 m k ≤ g8RectangleCost2342 m l := by
  unfold g8RectangleCost2342
  have hL : max 0 (m-l/2) ≤ max 0 (m-k/2) := max_le_max le_rfl (by omega)
  have hR : max 0 (m-(l+1)/2) ≤ max 0 (m-(k+1)/2) := max_le_max le_rfl (by omega)
  have hmul := mul_le_mul hL hR (le_max_left _ _) (le_max_left _ _)
  omega

/-- Proportional G8 bound for an actual normalized route, with counts
only at the end of the trace. This uses no floor approximation. -/
theorem g8_route_proportional0005 {n : ℕ} {k c w : ℤ}
    (h : G8RankRoute0005 n k c w) (hn : 2≤n) (hk : 1≤k) :
    (g8RectQ2342 n k-(n:ℚ))*(w:ℚ) ≤ g8TailWeight2342 n*((c:ℚ)-n) := by
  have hnQ : (2:ℚ) ≤ n := by exact_mod_cast hn
  have hT : 0 < g8TailWeight2342 n := by
    unfold g8TailWeight2342
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hNu : 0 ≤ g8RectQ2342 n k-(n:ℚ) := by
    have hx := g8_rectangle_rank_monotone0005 n 1 k hk
    rw [g8_rectangle_one2342 n (by omega)] at hx
    apply sub_nonneg.mpr
    exact_mod_cast hx
  let θ := (g8RectQ2342 n k-(n:ℚ))/g8TailWeight2342 n
  have hθ : 0 ≤ θ := div_nonneg hNu hT.le
  have he : θ*g8TailWeight2342 n = g8RectQ2342 n k-(n:ℚ) := by
    exact div_mul_cancel₀ _ hT.ne'
  have hμ := g8_route_affine_bound0005 h θ hθ
  simp only [g8MinCost2342,if_pos (show 0<k by omega),Int.cast_natCast,he] at hμ
  have hh : (n:ℚ) ≤ (c:ℚ)-θ*w := by
    rwa [show g8RectQ2342 n k-(g8RectQ2342 n k-(n:ℚ)) = (n:ℚ) by ring,min_self] at hμ
  have hmul := mul_le_mul_of_nonneg_right hh hT.le
  nlinarith [congrArg (fun u : ℚ => u*(w:ℚ)) he]

#print axioms g8_route_proportional0005
end RectangularH3.ThirdG9
