import ShortJoint
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An exact, not infinitesimal, rank repair. Once a donor relation gives
η times the true residual row, divide inside the single rank space at
η ≠ 0. If every base-column leakage lies in the span of these residual
rows, recover the original base columns by subtracting the leakage.
The direct sum hypothesis is asserted on the base configuration only. -/
theorem exact_repair {I J : Type*}
    (S : Submodule ℂ V) (η : ℂ) (hη : η ≠ 0)
    (base shift : I → V) (residual : J → V)
    (hactual : ∀ i, base i + η • shift i ∈ S)
    (hres : ∀ j, η • residual j ∈ S)
    (hshift : ∀ i, shift i ∈ Submodule.span ℂ (Set.range residual))
    (hfull : Submodule.span ℂ (Set.range base) ⊔ Submodule.span ℂ (Set.range residual) = ⊤) :
    S = ⊤ := by
  have hr : Submodule.span ℂ (Set.range residual) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hh := S.smul_mem η⁻¹ (hres j)
    change residual j ∈ S
    simpa only [inv_smul_smul₀ hη] using hh
  have hb : Submodule.span ℂ (Set.range base) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hh := S.sub_mem (hactual i) (S.smul_mem η (hr (hshift i)))
    change base i ∈ S
    simpa only [add_sub_cancel_right] using hh
  exact top_unique (hfull ▸ sup_le hb hr)

/-- More general exact repair: shifts may lie in the fixed sum of
recovered residuals and untouched old/local pivot vectors. -/
theorem exact_repair_stable {I J K : Type*}
    (S : Submodule ℂ V) (η : ℂ) (hη : η ≠ 0)
    (base shift : I → V) (residual : J → V) (fixed : K → V)
    (hactual : ∀ i, base i + η • shift i ∈ S)
    (hres : ∀ j, η • residual j ∈ S)
    (hfix : ∀ k, fixed k ∈ S)
    (hshift : ∀ i, shift i ∈ Submodule.span ℂ (Set.range residual ∪ Set.range fixed))
    (hfull : Submodule.span ℂ (Set.range base) ⊔
      Submodule.span ℂ (Set.range residual ∪ Set.range fixed) = ⊤) :
    S = ⊤ := by
  let F : J ⊕ K → V := Sum.elim residual fixed
  have he : Set.range F = Set.range residual ∪ Set.range fixed := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      cases j
      · exact Or.inl ⟨_,rfl⟩
      · exact Or.inr ⟨_,rfl⟩
    · rintro (⟨j,rfl⟩|⟨k,rfl⟩)
      · exact ⟨.inl j,rfl⟩
      · exact ⟨.inr k,rfl⟩
  apply exact_repair S η hη base shift F hactual
  · intro j
    cases j with
    | inl j => exact hres j
    | inr k => exact S.smul_mem η (hfix k)
  · simpa [he] using hshift
  · rwa [he]

#print axioms exact_repair_stable
end
end RectangularH3.G59
