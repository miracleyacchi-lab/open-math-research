import Mathlib

namespace ResearchVerification

/-- Arithmetic for the exponent in the protected-denominator gap. -/
theorem primitiveRadicalExponent (H c t : ℕ) (ht : 1 ≤ t) :
    H + c + 1 + (H + 2*c + 1)*(t-1) + c = (H+2*c+1)*t := by
  calc
    _ = (H+2*c+1)*((t-1)+1) := by ring
    _ = _ := by congr 1; omega

/-- Elementary coefficient bound used to estimate 4*c*B. -/
theorem primitiveRadicalFourCost (c : ℕ) (hc : 1 ≤ c) : 4*c ≤ 5^c := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases hz : c = 0
    · subst c; norm_num
    · have h := ih (by omega)
      rw [pow_succ]
      omega

/-- The incompatible lower and upper rational gaps. -/
theorem primitiveRadicalGapContradiction (A B D : ℚ)
    (hA : 0 < A) (hB : 0 < B) (hBA : 25*A ≤ B)
    (hl : 1/(2*A) ≤ D) (hu : D < 4/B) : False := by
  have hpos : 0 < 2*A := by positivity
  have h : (1:ℚ)/(2*A) < 4/B := lt_of_le_of_lt hl hu
  have h' := (div_lt_div_iff₀ hpos hB).1 h
  nlinarith

/-- Passing from the exact mr inequality to the next radical-prime bound. -/
theorem primitiveRadicalNextPrime (m r H c f : ℕ)
    (hm : 1 ≤ m) (hc : 1 ≤ c) (hH : H = m*f)
    (hg : m*r+c ≤ (H+2*c+1)*2^c+1) :
    r ≤ 2^c*(f+2*c+1) := by
  have h1 : m*r ≤ (H+2*c+1)*2^c := by omega
  have h2 : 2*c+1 ≤ m*(2*c+1) := by
    simpa using Nat.mul_le_mul_right (2*c+1) hm
  have h3 : H+2*c+1 ≤ m*(f+2*c+1) := by
    rw [hH, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  have h4 := Nat.mul_le_mul_right (2^c) h3
  have h5 : m*r ≤ m*(2^c*(f+2*c+1)) := by
    calc
      m*r ≤ (H+2*c+1)*2^c := h1
      _ ≤ (m*(f+2*c+1))*2^c := h4
      _ = _ := by ring
  by_contra! hbad
  have h6 : m*(2^c*(f+2*c+1)) < m*r :=
    Nat.mul_lt_mul_of_pos_left hbad (by omega)
  omega

end ResearchVerification

#print axioms ResearchVerification.primitiveRadicalExponent
#print axioms ResearchVerification.primitiveRadicalFourCost
#print axioms ResearchVerification.primitiveRadicalGapContradiction
#print axioms ResearchVerification.primitiveRadicalNextPrime
