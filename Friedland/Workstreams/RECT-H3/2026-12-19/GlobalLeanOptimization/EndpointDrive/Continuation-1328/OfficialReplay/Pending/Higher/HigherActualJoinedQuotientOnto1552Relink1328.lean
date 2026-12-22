import HigherActualSpareScalarJoin1552Relink1328

namespace RectangularH3.LowDeficit
open Module

/-- The scalar load does not alter surjectivity: in the actual joined
quotient the original horizontal core still has precisely its old image.
The witness has every spare and scalar input literally zero. -/
theorem higher_actual_joined_quotient_onto1552
    {I U Y W : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W]
    (F : I → U →ₗ[ℂ] W) (G : I ⊕ Fin n → U →ₗ[ℂ] W)
    (C : I ⊕ Fin n → Y →ₗ[ℂ] W)
    (hG : ∀ i, G (.inl i) = F i)
    (hF : Function.Surjective (higherRowSum F)) :
    Function.Surjective (higher_t0_quotient G C) := by
  intro w
  obtain ⟨v,hv⟩ := hF w
  refine ⟨(Sum.elim v (fun _ => 0),0),?_⟩
  change higherRowSum G (Sum.elim v (fun _ => 0)) + higherRowSum C 0 = w
  rw [map_zero,add_zero,← hv]
  simp [higherRowSum,LinearMap.sum_apply,Fintype.sum_sum_type,hG]

#print axioms higher_actual_joined_quotient_onto1552
end RectangularH3.LowDeficit
