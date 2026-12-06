import Mathlib

namespace ResearchVerification.Erdos1052

/-- Arithmetic comparison for one source. Not a proof of the forest identities. -/
theorem jointPhase_one_source (t t' f f' d d' u : ℚ)
    (hd : 0 ≤ d) (hd' : 0 ≤ d') (hf' : 0 ≤ f') (hu : 0 ≤ u)
    (ht : t = f * (1 + d)) (ht' : t' = f' * (1 + d'))
    (hcomp : f ≤ f' * (1 + u)) :
    t ≤ t' * (1 + d) * (1 + u) := by
  have hprod : 0 ≤ f' * d' := mul_nonneg hf' hd'
  have hmono : f' ≤ t' := by nlinarith
  have hd1 : 0 ≤ 1 + d := by linarith
  have hu1 : 0 ≤ 1 + u := by linarith
  calc
    t = f * (1 + d) := ht
    _ ≤ f' * (1 + u) * (1 + d) := mul_le_mul_of_nonneg_right hcomp hd1
    _ ≤ t' * (1 + u) * (1 + d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmono hu1) hd1
    _ = t' * (1 + d) * (1 + u) := by ring

/-- Convert an elementary comparison to an upper bound on a ratio gap. -/
theorem jointPhase_gap (r b u : ℚ) (h : r ≤ (1 + b) * (1 + u)) :
    r - 1 ≤ b + u + b * u := by
  linarith [show (1 + b) * (1 + u) = 1 + (b + u + b * u) by ring]

#print axioms jointPhase_one_source
#print axioms jointPhase_gap

end ResearchVerification.Erdos1052
