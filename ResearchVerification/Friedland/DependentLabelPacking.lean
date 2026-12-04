import Mathlib

namespace ResearchVerification.Friedland

/-- Reverse sorted addition does not increase the larger of the two spreads. -/
theorem dependentPacking_reverseSpread (x y u v D : ℤ)
    (hxy : x ≤ y) (huv : v ≤ u)
    (h₁ : y - x ≤ D) (h₂ : u - v ≤ D) :
    -D ≤ (x+u)-(y+v) ∧ (x+u)-(y+v) ≤ D := by
  constructor <;> omega

/-- A total-load bound forces the largest integer load below capacity. -/
theorem dependentPacking_maxLoad (H m C D T : ℤ)
    (hH : 1 ≤ H) (hlo : H*m-(H-1)*D ≤ T)
    (hhi : T ≤ H*C-(H-1)*(D-1)) : m ≤ C := by
  by_contra! hn
  have hm : C+1 ≤ m := by omega
  have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ H by omega)
  nlinarith

/-- Budget identity after base, pure and overlap equations. -/
theorem dependentPacking_rowBudget (b c r d E pure overlap : ℤ) :
    ((b-d)*(c-d)-(r-E)-pure)-(E-d+overlap) =
      b*c-r-d*(b+c-2)+d*(d-1)-(pure+overlap) := by
  ring

/-- Difference between large- and small-row demands. -/
theorem dependentPacking_adjacentDemand (b c r d : ℤ) :
    (b*c-r-d*(b+c-2)+d*(d-1))-
      (b*c-r-(d+1)*(b+c-2)+(d+1)*d) = b+c-2-2*d := by
  ring

/-- Arithmetic identity in the coprime family. -/
theorem dependentPacking_family (d c : ℤ) :
    let Q := d*(d+1)
    let M := 2*Q+3
    let b := d*M
    let a := (M-1)*c-b+2-(d+1)
    b*c-d*(a+b+c-2)=Q := by
  dsimp
  ring

/-- Exact ceiling slack, conditional only on the indicated polynomial identity. -/
theorem dependentPacking_slack (a b c d Q : ℤ)
    (heq : b*c = d*(a+b+c-2)+Q) :
    (a*d+Q)*(a+b+c-2)-a*b*c=Q*(b+c-2) := by
  rw [mul_assoc a b c, heq]
  ring

#print axioms dependentPacking_reverseSpread
#print axioms dependentPacking_maxLoad
#print axioms dependentPacking_rowBudget
#print axioms dependentPacking_adjacentDemand
#print axioms dependentPacking_family
#print axioms dependentPacking_slack
end ResearchVerification.Friedland
