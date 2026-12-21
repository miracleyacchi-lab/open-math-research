import ThirdG8AffineBound2342

namespace RectangularH3.ThirdG9

def g8TailWeight2342 (m : ℚ) : ℚ := m*(m-1)/2
abbrev g8RectQ2342 (m k : ℤ) : ℚ := (g8RectangleCost2342 m k : ℚ)
abbrev g8MinCost2342 (m k : ℤ) (θ : ℚ) : ℚ :=
  if 0 < k then min (m : ℚ) (g8RectQ2342 m k - θ*g8TailWeight2342 m)
  else -θ*g8TailWeight2342 m

/-- The isolated vertex over a positive-rank tail cannot violate the
actual minimum bound; both endpoint patterns are paid. -/
theorem g8_affine_isolated_step2342 (m k : ℤ) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (θ : ℚ) :
    g8MinCost2342 m k θ ≤ 1 + g8MinCost2342 (m-1) k θ := by
  have hmr : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hkr : 0 < k := by omega
  simp only [g8MinCost2342,if_pos hkr,Int.cast_sub,Int.cast_one,add_min]
  apply le_min
  · apply (min_le_left _ _).trans
    ring_nf
    exact le_rfl
  · have hi : ((m : ℚ)-2)*(g8RectQ2342 m k-m) ≤
        (m : ℚ)*(g8RectQ2342 (m-1) k-(m-1 : ℤ)) := by
      exact_mod_cast g8_isolated_complete_tail2342 m k hm hk
    have hn : 0 ≤ ((m : ℚ)-1)/2 := by linarith
    have hp := mul_le_mul_of_nonneg_right hi hn
    apply (g8_affine_between_endpoints2342 (g8TailWeight2342 m) (g8TailWeight2342 ((m:ℚ)-1))
      (1+g8RectQ2342 (m-1) k) (m : ℚ) (g8RectQ2342 m k) θ ?_ ?_ ?_ ?_).trans
    · ring_nf; exact le_rfl
    · unfold g8TailWeight2342
      exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
    · unfold g8TailWeight2342
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    · unfold g8TailWeight2342
      nlinarith
    · simp only [g8TailWeight2342,Int.cast_sub,Int.cast_one] at hp ⊢
      nlinarith

/-- Given the exact integer complete- and empty-tail comparisons for
one branch, the full affine estimate survives adjoining its actual
leading directed star. A zero residual rank uses only the complete-tail
weighted endpoint. -/
theorem g8_affine_selected_step2342 (m k g fee : ℤ) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hkg : g ≤ k) (θ : ℚ)
    (hComplete : g8RectangleCost2342 m k ≤ fee + g*(m-1) + g8RectangleCost2342 (m-1) (k-g))
    (hEmpty : 2*(g8RectangleCost2342 m k-m) ≤
      m*(fee+g*(m-1)+g8EmptyTail2342 (m-1) (k-g)-m)) :
    g8MinCost2342 m k θ ≤
      ((fee+g*(m-1) : ℤ) : ℚ) - θ*(m-1 : ℤ) + g8MinCost2342 (m-1) (k-g) θ := by
  have hmr : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hkr : 0 < k := by omega
  have hComp : g8MinCost2342 m k θ ≤
      ((fee+g*(m-1) : ℤ) : ℚ) - θ*(m-1 : ℤ) +
        (g8RectQ2342 (m-1) (k-g) - θ*g8TailWeight2342 (m-1 : ℤ)) := by
    simp only [g8MinCost2342,if_pos hkr]
    apply (min_le_right _ _).trans
    have hcc : g8RectQ2342 m k ≤ ((fee+g*(m-1) : ℤ) : ℚ) + g8RectQ2342 (m-1) (k-g) := by
      exact_mod_cast hComplete
    simp only [g8TailWeight2342,Int.cast_sub,Int.cast_one] at *
    nlinarith
  by_cases hs : 0 < k-g
  · simp only [g8MinCost2342,if_pos hs,add_min]
    apply le_min _ hComp
    have he : g8EmptyTail2342 (m-1) (k-g) = m-1 := if_pos hs
    have hh : 2*(g8RectQ2342 m k-(m : ℚ)) ≤
      (m : ℚ)*(((fee+g*(m-1) : ℤ) : ℚ) + (m-1 : ℤ)-m) := by
      rw [he] at hEmpty
      exact_mod_cast hEmpty
    have hv := mul_le_mul_of_nonneg_right hh (show 0 ≤ ((m : ℚ)-1)/2 by linarith)
    simp only [g8MinCost2342,if_pos hkr]
    apply (g8_affine_between_endpoints2342 (g8TailWeight2342 m) ((m:ℚ)-1)
      (((fee+g*(m-1) : ℤ) : ℚ)+(m:ℚ)-1) (m:ℚ) (g8RectQ2342 m k) θ ?_ ?_ ?_ ?_).trans
    · push_cast; ring_nf; exact le_rfl
    · unfold g8TailWeight2342; exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
    · linarith
    · unfold g8TailWeight2342
      exact (le_div_iff₀ (by norm_num)).2 (by nlinarith [mul_nonneg (show 0≤(m:ℚ)-2 by linarith) (show 0≤(m:ℚ)-1 by linarith)])
    · simp only [g8TailWeight2342,Int.cast_sub,Int.cast_one] at hv ⊢
      nlinarith
  · have hz : k-g=0 := by omega
    have hc : g8RectangleCost2342 (m-1) (k-g) = 0 := by
      rw [hz]
      simp [g8RectangleCost2342,max_eq_right (show 0 ≤ m-1 by omega)]
    have hZero : g8RectQ2342 (m-1) (k-g) = 0 := by exact_mod_cast hc
    have hTail : g8MinCost2342 (m-1) (k-g) θ = -θ*g8TailWeight2342 (m-1 : ℤ) :=
      if_neg hs
    rw [hTail]
    simpa only [hZero,zero_sub,neg_mul] using hComp

#print axioms g8_affine_isolated_step2342
#print axioms g8_affine_selected_step2342
end RectangularH3.ThirdG9
