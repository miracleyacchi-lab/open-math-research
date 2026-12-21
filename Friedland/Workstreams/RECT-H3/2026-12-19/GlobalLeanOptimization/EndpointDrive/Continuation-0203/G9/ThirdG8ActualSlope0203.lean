import ThirdG8ActualPartialStar0203
import ThirdG8SingleStar2342

namespace RectangularH3.ThirdG9

/-- Full-width proportional loss controls every smaller original donor.
The proof works directly with the exact two integer half-ranks in the
rectangle cost, including the transition to the flat branch. -/
theorem g8_actual_slope_step0203 (m r : ℕ) (hm : 2≤m) (hr : 0<r) :
    g8StarSlope0203 (m+1) r ≤ g8StarSlope0203 m r := by
  have hmQ : (2:ℚ)≤m := by exact_mod_cast hm
  have hleft : 0<g8TailWeight2342 (m+1) := by
    unfold g8TailWeight2342
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hright : 0<g8TailWeight2342 m := by
    unfold g8TailWeight2342
    exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  let α : ℚ := ((r:ℤ)/2 : ℤ)
  let β : ℚ := (((r:ℤ)+1)/2 : ℤ)
  have hsum : α+β=r := by
    dsimp [α,β]
    exact_mod_cast (show (r:ℤ)/2+((r:ℤ)+1)/2=(r:ℤ) by omega)
  have hab : α*β ≤ ((r:ℚ)^2)/4 := by
    nlinarith only [sq_nonneg (α-β),congrArg (fun x : ℚ => x^2) hsum]
  unfold g8StarSlope0203
  push_cast
  apply (div_le_div_iff₀ hleft hright).mpr
  by_cases hFlat : 2*m<r
  · have hfull : g8RectQ2342 m r = (m:ℚ)^2 := by
      change (g8RectangleCost2342 m r : ℚ) = _
      rw [g8RectangleCost2342,max_eq_left (by omega : (m:ℤ)-((r:ℤ)+1)/2≤0)]
      push_cast
      ring
    have hCap : g8RectQ2342 ((m:ℤ)+1) r ≤ ((m:ℚ)+1)^2 := by
      have h : g8RectQ2342 ((m:ℤ)+1) r ≤
          (((m:ℤ)+1 : ℤ):ℚ)*(((m:ℤ)+1 : ℤ):ℚ) := by
        exact_mod_cast g8_rectangle_le_square2342 ((m:ℤ)+1) r
      push_cast at h
      simpa [pow_two] using h
    rw [hfull]
    have hScale := mul_le_mul_of_nonneg_right
      (show g8RectQ2342 ((m:ℤ)+1) r-((m:ℚ)+1) ≤ ((m:ℚ)+1)^2-((m:ℚ)+1) by linarith)
      hright.le
    unfold g8TailWeight2342 at hScale ⊢
    linarith [show (((m:ℚ)+1)^2-((m:ℚ)+1))*((m:ℚ)*((m:ℚ)-1)/2) =
      ((m:ℚ)^2-(m:ℚ))*(((m:ℚ)+1)*(((m:ℚ)+1)-1)/2) by ring]
  · have hLe : r≤2*m := by omega
    have hLeQ : (r:ℚ)≤2*(m:ℚ) := by exact_mod_cast hLe
    have hexpand (n : ℤ) (hn : (m:ℤ)≤n) :
        g8RectQ2342 n r = (r:ℚ)*n-α*β := by
      change (g8RectangleCost2342 n r:ℚ) = _
      rw [g8RectangleCost2342,max_eq_right (by omega : 0≤n-(r:ℤ)/2),
        max_eq_right (by omega : 0≤n-((r:ℤ)+1)/2)]
      push_cast
      change (n:ℚ)*(n:ℚ)-((n:ℚ)-α)*((n:ℚ)-β)=(r:ℚ)*n-α*β
      nlinarith only [hsum, congrArg (fun x : ℚ => x*(n:ℚ)) hsum]
    have hmargin : 0≤((r:ℚ)-1)*((m:ℚ)+1)-2*α*β := by
      by_cases h1 : r=1
      · subst r
        norm_num [α,β]
      · have hrQ : (2:ℚ)≤r := by exact_mod_cast (show 2≤r by omega)
        have htest := mul_nonneg (show 0≤(r:ℚ)-1 by linarith)
          (show 0≤(m:ℚ)-(r:ℚ)/2 by linarith)
        nlinarith only [hrQ,htest,hab]
    have hprod := mul_nonneg (show 0≤(m:ℚ) by positivity) hmargin
    rw [hexpand ((m:ℤ)+1) (by omega),hexpand m le_rfl]
    push_cast
    unfold g8TailWeight2342
    nlinarith only [hprod]

#print axioms g8_actual_slope_step0203
end RectangularH3.ThirdG9
