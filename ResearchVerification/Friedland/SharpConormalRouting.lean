import Mathlib

namespace ResearchVerification.Friedland

/-- The two-layer square leaves the sharp exterior-arm budget. -/
theorem sharpConormalArmBudget (k d L : ℕ) (h : k * d ≤ 2 * k + L) :
    k * (d - 2) ≤ L := by
  by_cases hd : d ≤ 2
  · simp [Nat.sub_eq_zero_of_le hd]
  · have he : k * d = k * (d - 2) + k * 2 := by
      calc
        k * d = k * ((d - 2) + 2) := by
          congr 1
          omega
        _ = _ := by rw [Nat.mul_add]
    omega

/-- The three supported entries annihilate the constant and node vectors. -/
theorem routedTripleIdentities {F : Type*} [CommRing F] (a b c : F) :
    (b-c)+(c-a)+(a-b)=0 ∧ a*(b-c)+b*(c-a)+c*(a-b)=0 := by
  constructor <;> ring

/-- The missing component of a routed evaluation. -/
theorem routedTripleEvaluation {F : Type*} [CommRing F] (a b c j : F) :
    (b-j)*(c-a)+(c-j)*(a-b) = -(a-j)*(b-c) := by ring

/-- The two unrouted coefficients are determined by the two sum constraints. -/
theorem routedLastTwo {F : Type*} [Field F] {a b x y : F}
    (hab : a ≠ b) (h0 : x+y=0) (h1 : a*x+b*y=0) : x=0 ∧ y=0 := by
  have h : (a-b)*x=0 := by linear_combination h1 - b*h0
  have hx : x=0 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)
  exact ⟨hx, by simpa [hx] using h0⟩

end ResearchVerification.Friedland
