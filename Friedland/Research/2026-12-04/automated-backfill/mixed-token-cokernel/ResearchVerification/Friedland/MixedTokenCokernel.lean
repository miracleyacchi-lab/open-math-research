import Mathlib

namespace ResearchVerification.Friedland

/-- Scalar instance of the triangular mixed-token limit. -/
theorem mixedTokenTriangularKernel {F : Type*} [Field F]
    (u v w x y : F) (hu : u ≠ 0) (hv : v ≠ 0)
    (h₁ : u * y = 0) (h₂ : v * x + w * y = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := (mul_eq_zero.mp h₁).resolve_left hu
  have hx' : v * x = 0 := by simpa [hy] using h₂
  exact ⟨(mul_eq_zero.mp hx').resolve_left hv, hy⟩

/-- The primary cokernel preserves the row budget. -/
theorem mixedCokernelBudget (n h d p : ℤ) :
    (n*h - min d p) - (d - min d p) = n*h - d := by ring

/-- The primary surplus family has perfect dimension count. -/
theorem mixedSurplusPerfect (v : ℤ) :
    (15*v)*((2*v+8)+3*(2*v+8)) = 10*(2*v)*(3*(2*v+8)) := by ring

/-- Each group containing at least two pure labels can lose primary rows. -/
theorem mixedSurplusAtTwo (v : ℤ) :
    2*(2*v+8-2-1)-(3*v-8) = v+18 := by ring

/-- More pure labels than carries in the infinite obstruction family. -/
theorem mixedSurplusPigeonholeBudget (v : ℤ) (hv : 17 ≤ v) :
    3*(2*v+8) < 9*v-24 := by omega

#print axioms mixedTokenTriangularKernel
#print axioms mixedCokernelBudget
#print axioms mixedSurplusPerfect
#print axioms mixedSurplusAtTwo
#print axioms mixedSurplusPigeonholeBudget
end ResearchVerification.Friedland
