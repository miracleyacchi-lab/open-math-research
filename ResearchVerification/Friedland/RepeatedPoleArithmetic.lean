import Mathlib

namespace ResearchVerification.Friedland.RepeatedPoleArithmetic

/-- One column per pole with repeated target rows. -/
def repeatedCapacity (D e h s n : ℕ) : ℕ := min n (min e (s * min h D))

/-- In the orientation D ≤ e, repeated rows dominate diagonal matching. -/
theorem repeated_dominates (D e h s n : ℕ) (hDe : D ≤ e) (hs : 1 ≤ s) :
    min n (min (s*h) D) ≤ repeatedCapacity D e h s n := by
  unfold repeatedCapacity
  by_cases hh : h ≤ D
  · rw [min_eq_left hh]
    omega
  · have hh' : D ≤ h := by omega
    rw [min_eq_right hh']
    have hmul : D ≤ s*D := by
      calc
        D = 1*D := by simp
        _ ≤ s*D := Nat.mul_le_mul_right D hs
    omega

/-- In the uncapped range the guarantee is the full anchor budget. -/
theorem repeated_uncapped (D e h s n : ℕ) (hh : h ≤ D) (he : s*h ≤ e) :
    repeatedCapacity D e h s n = min n (s*h) := by
  simp [repeatedCapacity, min_eq_left hh, min_eq_right he]

/-- Exact marked-cell dimension budget for the family. -/
theorem repeated_cell_budget (D e s : ℤ) :
    D*(D*e-s)+e*(2*D)+D*s = (D+2)*D*e := by ring

/-- Exact global dimension budget after gluing s anchors per cell. -/
theorem repeated_perfect_family (D E : ℤ) :
    (2*D*(D*E-1))*((D+2)+D*(D*E-1)+2*D*E-2) =
      (D+2)*D*(D*E-1)*(2*D*E) := by ring

/-- Positive critical-range gap of the sorted family. -/
theorem repeated_critical_gap (D E : ℤ) :
    (D+1)*(2*D*E-1)-D*(D*E-1) = D^2*E+2*D*E-1 := by ring

#print axioms repeated_dominates
#print axioms repeated_uncapped
#print axioms repeated_cell_budget
#print axioms repeated_perfect_family
#print axioms repeated_critical_gap

end ResearchVerification.Friedland.RepeatedPoleArithmetic
