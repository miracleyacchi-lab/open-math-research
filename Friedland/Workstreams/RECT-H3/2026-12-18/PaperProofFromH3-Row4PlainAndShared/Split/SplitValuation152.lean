import Mathlib.Tactic

namespace RectangularH3.SmallWide.SplitValuation152

/-- A tail term is killed at a core evaluation after removing the common
packet scale. All exponents are integers, including negative valuations. -/
theorem core_before_tail (P q h : ℤ) (hP : q < P) (hh : 1 ≤ h) (hq : h ≤ q) :
    q + 1 - P*q < h - P*(q-h) := by
  have hp : 1 ≤ P-q := by omega
  have hm : 0 ≤ (P-q-1)*h := mul_nonneg (by omega) (by omega)
  have hn : 0 ≤ (h-1)*(q+1) := mul_nonneg (by omega) (by omega)
  nlinarith

/-- At tail evaluation h, each earlier tail leads the core rows; the
remaining tail rows have strictly later valuation.  This is precisely
the order used by the split-ladder basis restrictions. -/
theorem tail_packet_order (P q r h s : ℤ) (hP : 0 < P)
    (hr : r < h) (hs : h < s) :
    r - P*(q-h) < h - P*(q-h) ∧
    h - P*(q-h) < h - P*(q-s) := by
  constructor
  · linarith
  · have hm := mul_pos hP (sub_pos.mpr hs)
    nlinarith

theorem earlier_tail_order (P q h r s : ℤ) (hrs : r < s) :
    r - P*(q-h) < s - P*(q-h) := by
  linarith

theorem core_internal_order (k v j J : ℤ) (h : j < J) :
    j+v-k < J+v-k := by
  omega

/-- The core tokens and the tail tokens have total weight d*(k+q).
This separates count verification from the geometric limit. -/
theorem token_budget (d k q : ℤ) :
    (d*(k+d+1)-d*(d+1)) + (q*(d+q+1)-q*(q+1)) = d*(k+q) := by
  ring

#print axioms core_before_tail
#print axioms tail_packet_order
end RectangularH3.SmallWide.SplitValuation152
