import X2QuarticNativeCompensation0245

namespace RectangularH3.X2
open scoped BigOperators

/-- The compensating third-arm coefficients are drawn from the original
next-owner labels; membership in the actual projected donor kernel is
the only linear condition needed for their existence. -/
theorem quartic_actual_compensator_0245
    {m n b r : ℕ} (y : Fin r → Fin b → ℂ)
    (p : Fin m → Fin r) (pn : Fin n → Fin r) (w : Fin m → ℂ)
    {U : Type*} [AddCommGroup U] [Module ℂ U] (F : (Fin b → ℂ) →ₗ[ℂ] U)
    (hF : F.ker = Submodule.span ℂ (Set.range (y ∘ pn)))
    (hW : (∑ j, w j • y (p j)) ∈ F.ker) :
    ∃ v : Fin n → ℂ, ∀ l,
      (∑ j, w j * y (p j) l) + (∑ j, v j * y (pn j) l) = 0 := by
  rw [hF] at hW
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun (y ∘ pn)).mp hW
  refine ⟨fun j => -u j,?_⟩
  intro l
  have he := congrFun hu l
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply] at he
  simp only [neg_mul,Finset.sum_neg_distrib]
  rw [he,add_neg_cancel]

#print axioms quartic_actual_compensator_0245
end RectangularH3.X2
