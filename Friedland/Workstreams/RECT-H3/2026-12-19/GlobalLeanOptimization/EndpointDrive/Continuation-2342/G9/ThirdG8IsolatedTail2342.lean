import ThirdG8RectangleCost2342
import ThirdG8SingleStar2342

namespace RectangularH3.ThirdG9

/-- Isolated first label plus a complete tail pays the required
proportion, without distinguishing the parity of m or any label. -/
theorem g8_isolated_complete_tail2342 (m k : ℤ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (m-2)*(g8RectangleCost2342 m k-m) ≤
      m*(g8RectangleCost2342 (m-1) k-(m-1)) := by
  unfold g8RectangleCost2342
  by_cases h : m-1 ≤ (k+1)/2
  · rw [max_eq_left (by omega : m-1-(k+1)/2 ≤ 0)]
    have h₀ : 0 ≤ max 0 (m-k/2) := le_max_left _ _
    have h₁ : 0 ≤ max 0 (m-(k+1)/2) := le_max_left _ _
    have hh := mul_nonneg (show 0 ≤ m-2 by omega) (mul_nonneg h₀ h₁)
    nlinarith
  · have hv : 0 ≤ m-(k+1)/2 := by omega
    have hu : 0 ≤ m-k/2 := by omega
    have hv' : 0 ≤ m-1-(k+1)/2 := by omega
    have hu' : 0 ≤ m-1-k/2 := by omega
    rw [max_eq_right hu,max_eq_right hv,max_eq_right hu',max_eq_right hv']
    by_cases he : k%2=0
    · have hk' : (k+1)/2=k/2 := by omega
      rw [hk']
      have hm' : 0 ≤ m-(k/2+1) := by omega
      have hk'' : 0 ≤ 2*(k/2)-1 := by omega
      have h0 : 0 ≤ k/2-1 := by omega
      nlinarith [mul_nonneg hm' hk'']
    · have hk' : (k+1)/2=k/2+1 := by omega
      rw [hk']
      have h0 : 0 ≤ k/2 := by omega
      have h1 : 0 ≤ m-(k/2+1) := by omega
      nlinarith [mul_nonneg h0 h1]

#print axioms g8_isolated_complete_tail2342
end RectangularH3.ThirdG9
