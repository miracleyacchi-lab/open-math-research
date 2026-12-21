import ThirdG8RectangleCost2342

namespace RectangularH3.ThirdG9

theorem g8_rectangle_le_square2342 (m k : ℤ) : g8RectangleCost2342 m k ≤ m*m := by
  unfold g8RectangleCost2342
  have h := mul_nonneg (le_max_left 0 (m-k/2)) (le_max_left 0 (m-(k+1)/2))
  omega

theorem g8_rectangle_le_linear2342 (m k : ℤ) (hm : 0 ≤ m) (hk : 0 ≤ k) :
    g8RectangleCost2342 m k ≤ k*m := by
  by_cases h : m ≤ k
  · exact (g8_rectangle_le_square2342 m k).trans (mul_le_mul_of_nonneg_right h hm)
  · unfold g8RectangleCost2342
    have hl : 0 ≤ m-k/2 := by omega
    have hr : 0 ≤ m-(k+1)/2 := by omega
    rw [max_eq_right hl,max_eq_right hr]
    have hs : k/2+(k+1)/2=k := by omega
    have hu : 0 ≤ k/2 := by omega
    have hv : 0 ≤ (k+1)/2 := by omega
    nlinarith [mul_nonneg hu hv,congrArg (fun t : ℤ => m*t) hs]

theorem g8_rectangle_one2342 (m : ℤ) (hm : 1 ≤ m) :
    g8RectangleCost2342 m 1 = m := by
  unfold g8RectangleCost2342
  norm_num
  rw [max_eq_right (show 0 ≤ m by omega),max_eq_right (show 0 ≤ m-1 by omega)]
  ring

theorem g8_rectangle_two2342 (m : ℤ) (hm : 1 ≤ m) :
    g8RectangleCost2342 m 2 = 2*m-1 := by
  unfold g8RectangleCost2342
  norm_num
  rw [max_eq_right (show 0 ≤ m-1 by omega)]
  ring

def g8EmptyTail2342 (m k : ℤ) : ℤ := if 0 < k then m else 0

/-- The other induction endpoint: deleting all tail edges still pays
the single leading star with the same proportional complete-block
coefficient. Multiplication by m avoids any rationals or rounding. -/
theorem g8_single_star_empty_tail2342 (m k : ℤ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    2*(g8RectangleCost2342 m k-m) ≤ m*(2*k+g8EmptyTail2342 (m-1) k-m) ∧
    2*(g8RectangleCost2342 m k-m) ≤ m*(k+(m-1)+g8EmptyTail2342 (m-1) (k-1)-m) ∧
    (2 ≤ k → 2*(g8RectangleCost2342 m k-m) ≤
      m*(1+2*(m-1)+g8EmptyTail2342 (m-1) (k-2)-m)) := by
  have hs := g8_rectangle_le_square2342 m k
  have hl := g8_rectangle_le_linear2342 m k (by omega) (by omega)
  constructor
  · simp only [g8EmptyTail2342,if_pos (show 0 < k by omega)]
    nlinarith
  constructor
  · by_cases h : k=1
    · subst k
      rw [g8_rectangle_one2342 m (by omega)]
      simp [g8EmptyTail2342]
    · simp only [g8EmptyTail2342,if_pos (show 0 < k-1 by omega)]
      by_cases hmk : m ≤ k
      · nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ k-m by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-k by omega)]
  · intro hk'
    by_cases h : k=2
    · subst k
      rw [g8_rectangle_two2342 m (by omega)]
      norm_num [g8EmptyTail2342]
      nlinarith [mul_nonneg (show 0 ≤ m-2 by omega) (show 0 ≤ m-1 by omega)]
    · simp only [g8EmptyTail2342,if_pos (show 0 < k-2 by omega)]
      nlinarith

#print axioms g8_single_star_empty_tail2342
end RectangularH3.ThirdG9
