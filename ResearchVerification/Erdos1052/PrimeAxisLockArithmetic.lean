import Mathlib

namespace ResearchVerification

/-- A prime-power factor larger than the old index leaves a small cofactor. -/
theorem erdos1052_axis_cofactor_lt (u Q t C : ℕ)
    (hQ : u < Q) (ht : 0 < t) (h : t * Q ≤ C * u) : t < C := by
  by_contra! hn
  have h₁ : C * u ≤ t * u := Nat.mul_le_mul_right u hn
  have h₂ : t * u < t * Q := mul_lt_mul_of_pos_left hQ ht
  omega

/-- Two disjoint factors larger than the old index cannot fit a bounded ratio. -/
theorem erdos1052_axis_unique_large (u Q R C v : ℕ)
    (hQ : u < Q) (hR : u < R) (hu : C ≤ u)
    (hp : Q * R ≤ v) (hv : v ≤ C * u) : False := by
  have h₁ : u + 1 ≤ Q := by omega
  have h₂ : u + 1 ≤ R := by omega
  have h₃ : (u + 1) * (u + 1) ≤ Q * R := Nat.mul_le_mul h₁ h₂
  have h₄ : C * u ≤ u * u := Nat.mul_le_mul_right u hu
  have h₅ : u * u < (u + 1) * (u + 1) := by nlinarith
  omega

/-- An already large prime axis cannot be raised at a bounded ratio. -/
theorem erdos1052_axis_no_raise (C t q R v : ℕ)
    (hR : 0 < R) (hq : C * t < q)
    (hv : q * R ≤ v) (hcap : v ≤ C * (t * R)) : False := by
  have h₁ : (C * t) * R < q * R := mul_lt_mul_of_pos_right hq hR
  rw [← Nat.mul_assoc] at hcap
  omega

#print axioms erdos1052_axis_cofactor_lt
#print axioms erdos1052_axis_unique_large
#print axioms erdos1052_axis_no_raise

end ResearchVerification
