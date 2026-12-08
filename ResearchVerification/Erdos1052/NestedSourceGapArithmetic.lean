import Mathlib

namespace ResearchVerification.Erdos1052

/-- An even affine multiplier and odd input/intercept give an even defect. -/
theorem nestedSourceEvenDefect (A B p : ℤ)
    (hA : 2 ∣ A) (hB : 2 ∣ B - 1) (hp : 2 ∣ p - 1) :
    2 ∣ (A - 1) * p - B := by
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := hB
  obtain ⟨w, hw⟩ := hp
  refine ⟨u * (2 * w + 1) - w - v - 1, ?_⟩
  have hB' : B = 2 * v + 1 := by omega
  have hp' : p = 2 * w + 1 := by omega
  rw [hu, hB', hp']
  ring

/-- Removing the multiple (A-1)(p-1) preserves divisibility. -/
theorem nestedSourceDefectDivisibility (A B p k : ℤ)
    (h : k ∣ (A - 1) * (p - 1)) :
    k ∣ (A - 1) * p - B ↔ k ∣ A - 1 - B := by
  obtain ⟨u, hu⟩ := h
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v - u, ?_⟩
    calc
      A - 1 - B = (A - 1) * p - B - (A - 1) * (p - 1) := by ring
      _ = k * v - k * u := by rw [hv, hu]
      _ = k * (v - u) := by ring
  · rintro ⟨v, hv⟩
    refine ⟨v + u, ?_⟩
    calc
      (A - 1) * p - B = A - 1 - B + (A - 1) * (p - 1) := by ring
      _ = k * v + k * u := by rw [hv, hu]
      _ = k * (v + u) := by ring

/-- Word-only congruence detector at a power of three. -/
theorem nestedSourceThreePowerTest (A B p : ℤ) (s : ℕ)
    (hA : (3 : ℤ)^s ∣ A - 1) (hp : 3 ∣ p - 1) :
    (3 : ℤ)^(s+1) ∣ (A - 1) * p - B ↔ (3 : ℤ)^(s+1) ∣ A - 1 - B := by
  apply nestedSourceDefectDivisibility
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := hp
  refine ⟨u * v, ?_⟩
  rw [hu, hv, pow_succ]
  ring

end ResearchVerification.Erdos1052

#print axioms ResearchVerification.Erdos1052.nestedSourceEvenDefect
#print axioms ResearchVerification.Erdos1052.nestedSourceDefectDivisibility
#print axioms ResearchVerification.Erdos1052.nestedSourceThreePowerTest
