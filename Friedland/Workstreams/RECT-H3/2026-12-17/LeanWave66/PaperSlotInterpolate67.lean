import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.Paper

theorem interpolate_independent {K I U V : Type*}
    [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {x : I → U} (hx : LinearIndependent K x) (z : I → V) :
    ∃ f : U →ₗ[K] V, ∀ i, f (x i) = z i := by
  classical
  let a : (I →₀ K) →ₗ[K] U := Finsupp.linearCombination K x
  have hker : LinearMap.ker a = ⊥ :=
    LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_finsuppLinearCombination.mp hx)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective a hker
  refine ⟨(Finsupp.linearCombination K z).comp g, fun i => ?_⟩
  have hgi := LinearMap.congr_fun hg (Finsupp.single i 1)
  change g (Finsupp.linearCombination K x (Finsupp.single i 1)) = Finsupp.single i 1 at hgi
  rw [Finsupp.linearCombination_single, one_smul] at hgi
  change Finsupp.linearCombination K z (g (x i)) = _
  rw [hgi, Finsupp.linearCombination_single, one_smul]

#print axioms interpolate_independent
end RectangularH3.Paper
