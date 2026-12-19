import CoreFanPhysicalTestKernel375
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! Moving prequotient columns may be reparametrized by the private row
gauge. Their first-order test costs only their original graph-coordinate
space: velocities within each selected plane are invisible to the same
target flag at the seed. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section

variable {K : Type*} [Field K] {k m w : ℕ}
variable {D W : Fin k → Type*} [∀ i, AddCommGroup (D i)] [∀ i, Module K (D i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

def physicalCrossGraphReadout381 (B : ∀ i, Submodule K (D i))
    (test : ∀ i, D i →ₗ[K] W i) (hB : ∀ i, B i ≤ ker (test i)) :
    (∀ i, Fin m → D i ⧸ B i) →ₗ[K] (∀ i, Fin m → W i) where
  toFun v i j := (B i).liftQ (test i) (hB i) (v i j)
  map_add' := by intro u v; funext i j; simp
  map_smul' := by intro s u; funext i j; simp

/-- This is the actual differentiated cross-motion term, evaluated in
the quotient graph tangent of the original pair domain. -/
theorem physical_cross_graph_test381 (B : ∀ i, Submodule K (D i))
    (test : ∀ i, D i →ₗ[K] W i) (hB : ∀ i, B i ≤ ker (test i))
    (v : ∀ i, Fin m → D i) :
    physicalCrossGraphReadout381 B test hB (fun i j => (B i).mkQ (v i j)) =
      fun i j => test i (v i j) := by
  funext i j
  rfl

omit [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] in
/-- No extra flag or graph coordinates are introduced by moving the
selected planes in their original preserved pair domains. -/
theorem physical_cross_graph_finrank381 [∀ i, FiniteDimensional K (D i)]
    (B : ∀ i, Submodule K (D i)) (hB : ∀ i, finrank K (D i ⧸ B i) = w) :
    finrank K (∀ i, Fin m → D i ⧸ B i) = k*m*w := by
  rw [Module.finrank_pi_fintype]
  have h (i : Fin k) : finrank K (Fin m → D i ⧸ B i) = m*w := by
    rw [Module.finrank_pi_fintype]
    simp [hB]
  simp [h,Nat.mul_assoc]

#print axioms physical_cross_graph_test381
#print axioms physical_cross_graph_finrank381
end
end RectangularH3.FortyEight.SmallWide
