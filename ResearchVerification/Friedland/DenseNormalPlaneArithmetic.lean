import Mathlib

namespace ResearchVerification

/-- The difference between the full Grassmannian dimension budget and the chart budget. -/
theorem denseNormalPlaneCapacity (k w : ℤ) :
    k * w = k * (w - 1) + k := by
  ring

/-- The local marked and free budget equals the signed ambient corank. -/
theorem denseNormalPlaneBudget (d b t h u : ℤ)
    (ht : t = (d - 1) * (b - 1) + 1 - h) :
    d * b * (t + u) - t * (d + b + (t + u) - 2) =
      t * h + (d * b - t) * u := by
  rw [ht]
  ring

/-- Grouping the first axis preserves the full signed rank budget. -/
theorem denseNormalPlaneGroupBudget (d b c t g : ℤ) :
    g * (d * b * c - t * (d + b + c - 2) - d * (g - 1) * t) =
      (d * g) * b * c - (g * t) * (d * g + b + c - 2) := by
  ring

#print axioms denseNormalPlaneCapacity
#print axioms denseNormalPlaneBudget
#print axioms denseNormalPlaneGroupBudget

end ResearchVerification
