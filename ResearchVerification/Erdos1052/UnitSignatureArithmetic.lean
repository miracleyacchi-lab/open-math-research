import Mathlib

namespace ResearchVerification

/-- At a zero of one child, the parent's deformed label is negative. -/
theorem unitSignature_parent_at_zero (m b u : ℝ) :
    m * b * (0 * u) - 1 = -1 := by
  simp

/-- The positive source equation forbids a zero in the root product. -/
theorem unitSignature_joint_root_nonzero (a e c r : ℝ)
    (ha : 0 < a) (he : 0 < e)
    (h : (a + 1) * (e + 1) = c * r) : r ≠ 0 := by
  intro hr
  rw [hr, mul_zero] at h
  have hp : 0 < (a + 1) * (e + 1) := by positivity
  linarith

/-- Single-source version of the same zero obstruction. -/
theorem unitSignature_single_root_nonzero (a c r : ℝ)
    (ha : 0 < a) (h : a + 1 = c * r) : r ≠ 0 := by
  intro hr
  rw [hr, mul_zero] at h
  linarith

end ResearchVerification

#print axioms ResearchVerification.unitSignature_parent_at_zero
#print axioms ResearchVerification.unitSignature_joint_root_nonzero
#print axioms ResearchVerification.unitSignature_single_root_nonzero
