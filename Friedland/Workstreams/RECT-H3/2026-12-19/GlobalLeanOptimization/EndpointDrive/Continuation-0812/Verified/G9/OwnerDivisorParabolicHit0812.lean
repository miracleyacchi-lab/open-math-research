import OwnerDivisorParabolic0812
import SmallDeficitSpareAxes0338
namespace RectangularH3.Backwards107

/-- Actual old first-axis Spare Hit, with unbounded gap and width. -/
theorem owner_divisor_even_spare0812 {d m t : ℕ}
    (hs : Strict (d+2) (2*m) (2*m+4*t+d))
    (h : (d+2)*(t*(4*t+2*d))<4*m+4*t+2*d) :
    allPencilSpareHit0243 (d+2) (2*m) (2*m+4*t+d) := by
  have hm : 0<m := by have := hs.first; have := hs.ordered₁; omega
  exact spare_hit_zero_rank_mod0338 hs (Or.inl (by
    rw [(expected_owner_divisor_even0812 hm).mpr h]; simp))

theorem owner_divisor_odd_spare0812 {d m k : ℕ}
    (hs : Strict (d+3) (2*m+1) (2*m+4*k+d+4))
    (h : (d+3)*(4*k*k+6*k+2+2*d*k+d)<4*m+4*k+2*d+6) :
    allPencilSpareHit0243 (d+3) (2*m+1) (2*m+4*k+d+4) := by
  exact spare_hit_zero_rank_mod0338 hs (Or.inl (by
    rw [expected_owner_divisor_odd0812.mpr h]; simp))

#print axioms owner_divisor_even_spare0812
#print axioms owner_divisor_odd_spare0812
end RectangularH3.Backwards107
