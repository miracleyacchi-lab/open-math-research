import EvenDivisorPointwiseRank1405
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace RectangularH3.EvenDivisor

/-- When D has dimension at least two and no input supports a two
condition drop, all maps in D take values in a single actual line.
This is the exceptional alternative of V24 §6.160. -/
theorem solution_space_common_line1405 {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {k : ℕ} (D : Submodule ℂ (V →ₗ[ℂ] (Fin k→ℂ)))
    (hdim : 2≤Module.finrank ℂ D)
    (hNoTwo : ∀ (F G : D) x i j,F.val x i*G.val x j-F.val x j*G.val x i=0) :
    ∃ θ : Fin k→ℂ, θ≠0 ∧ ∀ (F : D) x,∃ c : ℂ,F.val x=c • θ := by
  classical
  obtain ⟨F,hF⟩ := (Module.finrank_pos_iff_exists_ne_zero (R:=ℂ) (M:=D)).mp (by omega)
  have hex : ∃ x i,F.val x i≠0 := by
    by_contra! h
    apply hF
    apply Subtype.ext
    ext x i
    exact h x i
  obtain ⟨x,i,hi⟩:=hex
  have hR : ∀ y z j u,F.val y j*F.val z u-F.val y u*F.val z j=0 := by
    by_contra! h
    obtain ⟨y,z,j,u,hu⟩:=h
    have hle : Module.finrank ℂ D≤1 := finrank_le_one F (by
      intro G
      obtain ⟨c,hc⟩:=pointwise_rank_two_proportional1405 F.val G.val
        (hNoTwo F G) y z j u hu
      exact ⟨c,Subtype.ext hc.symm⟩)
    omega
  refine ⟨F.val x,?_,?_⟩
  · intro h
    apply hi
    exact congrFun h i
  · intro G y
    exact pointwise_common_line1405 F.val G.val hR (hNoTwo F G) x i hi y

#print axioms solution_space_common_line1405
end RectangularH3.EvenDivisor
