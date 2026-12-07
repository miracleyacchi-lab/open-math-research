import Mathlib

namespace ResearchVerification

/-- The number of triples and spare quadruples in the multi-triple construction. -/
theorem multiTriplePacking (a k t w b : ℤ)
    (ht : t = 4*k-a) (hw : w = k-t) (hb : 2*b = t+1) :
    3*t+4*w = a ∧ (b ≤ w ↔ 10*k ≤ 3*a-1) := by
  constructor
  · omega
  · constructor <;> intro H <;> omega

/-- Exact integer correction threshold for odd square one-free-strip blocks. -/
theorem multiTripleThreshold (h q K : ℤ) :
    (2*h+1)*(h*h+q) ≤ K*(4*q+4*h-1) ↔
      (2*h+1)*h*h-K*(4*h-1) ≤ (4*K-(2*h+1))*q := by
  constructor <;> intro H <;> nlinarith only [H]

end ResearchVerification

#print axioms ResearchVerification.multiTriplePacking
#print axioms ResearchVerification.multiTripleThreshold
