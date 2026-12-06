import Mathlib

namespace ResearchVerification.Erdos1052.MultiRootSlackArithmetic

/-- Elementary congruence used in the positive elimination argument. -/
theorem pow_sub_dvd (p z u : ℤ) (r : ℕ) :
    p ∣ (p * z + u)^r - u^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨(p * z + u) * k + z * u^r, ?_⟩
    calc
      (p * z + u)^(r+1) - u^(r+1) =
          ((p*z+u)^r-u^r)*(p*z+u)+u^r*(p*z) := by
            simp only [pow_succ]
            ring
      _ = p * ((p*z+u)*k+z*u^r) := by rw [hk]; ring

/-- Clear the dyadic denominator without dividing modulo the root prime. -/
theorem positive_elimination (p z u v x c : ℤ) (r : ℕ)
    (h : v*x = p*z+u) (hs : p ∣ c*x^r+1) :
    p ∣ c*u^r+v^r := by
  have hd : p ∣ (v*x)^r-u^r := by
    rw [h]
    exact pow_sub_dvd p z u r
  obtain ⟨j, hj⟩ := hd
  obtain ⟨k, hk⟩ := hs
  refine ⟨v^r*k-c*j, ?_⟩
  calc
    c*u^r+v^r = v^r*(c*x^r+1)-c*((v*x)^r-u^r) := by rw [mul_pow]; ring
    _ = p*(v^r*k-c*j) := by rw [hk,hj]; ring

/-- Discriminant identity for two singleton new components. -/
theorem two_root_discriminant (x y : ℤ) :
    (4*x-2)^2-4*(4*x*y+1) = 16*x*(x-1-y) := by ring

#print axioms pow_sub_dvd
#print axioms positive_elimination
#print axioms two_root_discriminant

end ResearchVerification.Erdos1052.MultiRootSlackArithmetic
