import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RectangularH3.ThirdG9
variable {K A B C : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

/-- The two donor data share the same single bridge value, not two
independent copies of its ambient space. -/
def g8SingleBridgeKernel (f : A →ₗ[K] C) (g : B →ₗ[K] C) : Submodule K (A × B) :=
  LinearMap.ker (f.coprod (-g))

theorem g8_mem_single_bridge (f : A →ₗ[K] C) (g : B →ₗ[K] C) (p : A × B) :
    p ∈ g8SingleBridgeKernel f g ↔ f p.1 = g p.2 := by
  rw [g8SingleBridgeKernel, LinearMap.mem_ker, LinearMap.coprod_apply,
    LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero]

theorem g8_single_bridge_dimension_exact [FiniteDimensional K A] [FiniteDimensional K B]
    (f : A →ₗ[K] C) (g : B →ₗ[K] C) :
    Module.finrank K (g8SingleBridgeKernel f g) +
      Module.finrank K ↥(LinearMap.range f ⊔ LinearMap.range g) =
        Module.finrank K A + Module.finrank K B := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.coprod (-g))
  rw [LinearMap.range_coprod,LinearMap.range_neg,Module.finrank_prod] at h
  rw [g8SingleBridgeKernel,add_comm]
  exact h

/-- When a calculation deducts the bridge's entire ambient size, the
correction is exactly the deficit of the sum of the two actual images.
It is paid once, and it is zero only if that sum fills the bridge. -/
theorem g8_single_bridge_deficit_once [FiniteDimensional K A] [FiniteDimensional K B]
    [FiniteDimensional K C] (f : A →ₗ[K] C) (g : B →ₗ[K] C) :
    Module.finrank K (g8SingleBridgeKernel f g) + Module.finrank K C =
      Module.finrank K A + Module.finrank K B +
        (Module.finrank K C - Module.finrank K ↥(LinearMap.range f ⊔ LinearMap.range g)) := by
  have h := g8_single_bridge_dimension_exact f g
  have hle : Module.finrank K ↥(LinearMap.range f ⊔ LinearMap.range g) ≤ Module.finrank K C :=
    Submodule.finrank_le _
  omega

#print axioms g8_mem_single_bridge
#print axioms g8_single_bridge_dimension_exact
#print axioms g8_single_bridge_deficit_once
end RectangularH3.ThirdG9
