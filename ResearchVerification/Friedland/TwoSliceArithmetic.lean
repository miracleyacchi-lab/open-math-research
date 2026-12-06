import Mathlib

namespace ResearchVerification.Friedland

-- Local scalar algebra used in the two-slice strip proof.
theorem pencil_pair_zero {F : Type*} [Field F]
    (a b x y : F) (hab : a ≠ b)
    (h1 : x + y = 0) (h2 : a * x + b * y = 0) : x = 0 ∧ y = 0 := by
  have hp : (a - b) * x = 0 := by
    linear_combination h2 - b * h1
  have hx : x = 0 := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hab)
  exact ⟨hx, by simpa [hx] using h1⟩

-- Dimensions of the two independent-anchor strips and exterior rectangle.
theorem pencil_strip_dimension (u v l : ℤ) :
    l * (u + v - 2 * l) + 2 * (u - l) * (v - l) =
      2 * u * v - l * (u + v) := by ring

-- Flattening correction for dependent anchors prior to positive-part truncation.
theorem pencil_dependent_dimension (u v l r : ℤ) :
    (2 * u - l) * (v - l) - 2 * (r - l) =
      2 * (u * v - r) - l * (u + v - 2) + l * (l - u) := by ring

-- Perfect parameter count for (a,b,a+b-2) with rank ab/2.
theorem additive_axis_budget (a b : ℤ) :
    (a * b) * (a + b + (a + b - 2) - 2) =
      2 * a * b * (a + b - 2) := by ring

end ResearchVerification.Friedland
