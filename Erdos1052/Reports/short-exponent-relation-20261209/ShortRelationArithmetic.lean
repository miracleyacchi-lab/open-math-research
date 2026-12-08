import Mathlib

namespace ResearchVerification.Erdos1052.ShortRelationArithmetic

theorem even_source_aggregate (e s r : ℝ) (hr : 0 < r) (hs : 0 ≤ s)
    (he : r*r = e) (h : (13/24:ℝ)*e < (8/3:ℝ)*r*s) : e < 25*s*s := by
  have hlin : 13*r < 64*s := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_right hn hr.le
    nlinarith [hm, h, he]
  have hsmall : r < 5*s := by linarith
  have hpos : 0 < 5*s+r := by linarith
  nlinarith [mul_pos (sub_pos.mpr hsmall) hpos, he]

theorem source_lower_constant (e l : ℝ) (he : 41 ≤ e) (hl : l < (4/9:ℝ)) :
    (13/24:ℝ)*e < e*(1-l)-l := by
  have h := mul_pos (sub_pos.mpr hl) (show 0 < e+1 by linarith)
  nlinarith

end ResearchVerification.Erdos1052.ShortRelationArithmetic

#print axioms ResearchVerification.Erdos1052.ShortRelationArithmetic.even_source_aggregate
#print axioms ResearchVerification.Erdos1052.ShortRelationArithmetic.source_lower_constant
