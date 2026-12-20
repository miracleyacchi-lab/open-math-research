import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.FiveCorePoles.Cotangent

/-- One actual spare core row realizes all simultaneously assigned slot
values, on the same independent product slots, for any finite slot count. -/
theorem spare_core_map_of_independent_slots {S U W : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (v : S → U) (hv : LinearIndependent ℂ v) (w : S → W) :
    ∃ F : U →ₗ[ℂ] W, ∀ s, F (v s) = w s := by
  let K := Finsupp.linearCombination ℂ v
  have hK : Function.Injective K := hv
  obtain ⟨L,hL⟩ := K.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hK)
  refine ⟨(Finsupp.linearCombination ℂ w).comp L,?_⟩
  intro s
  have H (a : S →₀ ℂ) : L (K a) = a := congrArg (fun G : (S →₀ ℂ) →ₗ[ℂ] (S →₀ ℂ) => G a) hL
  have he : L (v s) = Finsupp.single s 1 := by simpa [K] using H (Finsupp.single s 1)
  change Finsupp.linearCombination ℂ w (L (v s)) = w s
  rw [he]
  simp

#print axioms spare_core_map_of_independent_slots
end RectangularH3.FiveCorePoles.Cotangent
