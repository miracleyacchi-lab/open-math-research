import CoreFanWeightedFlag358
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- When exchanging the next two labels preserves the one-step
intersection rank, the coefficient losses are nonincreasing.
This is a rank identity on the actual two-step flag. -/
theorem coefficient_losses_nonincrease452
    (Z₀ U W : Submodule K V)
    (hSymm : finrank K ↥(Z₀ ⊓ U)=finrank K ↥(Z₀ ⊓ W)) :
    (finrank K ↥(Z₀ ⊓ U):ℝ)-finrank K ↥((Z₀ ⊓ U) ⊓ W) ≤
      (finrank K Z₀:ℝ)-finrank K ↥(Z₀ ⊓ U) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Z₀ ⊓ U) (Z₀ ⊓ W)
  have hI : (Z₀ ⊓ U) ⊓ (Z₀ ⊓ W)=(Z₀ ⊓ U) ⊓ W := by
    apply le_antisymm
    · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
    · exact le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
  rw [hI,← hSymm] at h
  have hsup : (Z₀ ⊓ U) ⊔ (Z₀ ⊓ W) ≤ Z₀ := sup_le inf_le_left inf_le_left
  have hr := Submodule.finrank_mono hsup
  have hr' : finrank K ↥(Z₀ ⊓ U) + finrank K ↥(Z₀ ⊓ U) ≤
      finrank K Z₀+finrank K ↥((Z₀ ⊓ U) ⊓ W) := by omega
  have hreal : (finrank K ↥(Z₀ ⊓ U):ℝ) + finrank K ↥(Z₀ ⊓ U) ≤
      (finrank K Z₀:ℝ)+finrank K ↥((Z₀ ⊓ U) ⊓ W) := by exact_mod_cast hr'
  linarith

/-- Project an outside coefficient plane through the next flag loss:
its image rank is exactly the difference of the two intersection
ranks, with neither a generic-complement assumption nor a dimension
subtraction in the wrong quotient. -/
theorem outside_projected_width452
    (Z₀ U W : Submodule K V)
    (hSymm : finrank K ↥(Z₀ ⊓ U)=finrank K ↥(Z₀ ⊓ W)) :
    finrank K ((Z₀ ⊓ W).map (Z₀ ⊓ U).mkQ) +
      finrank K ↥((Z₀ ⊓ U) ⊓ W)=finrank K ↥(Z₀ ⊓ U) := by
  let F := (Z₀ ⊓ U).mkQ.domRestrict (Z₀ ⊓ W)
  have hr := F.finrank_range_add_finrank_ker
  have he : range F=(Z₀ ⊓ W).map (Z₀ ⊓ U).mkQ := by
    change range ((Z₀ ⊓ U).mkQ.comp (Z₀ ⊓ W).subtype)=_
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hc : ker F=(((Z₀ ⊓ U) ⊓ W).comap (Z₀ ⊓ W).subtype) := by
    rw [LinearMap.ker_domRestrict,Submodule.ker_mkQ]
    ext w
    constructor
    · intro hw
      exact ⟨hw,w.property.2⟩
    · exact fun hw => hw.1
  have hle : ((Z₀ ⊓ U) ⊓ W)≤Z₀ ⊓ W :=
    le_inf (inf_le_left.trans inf_le_left) inf_le_right
  rw [he,hc,(Submodule.comapSubtypeEquivOfLe hle).finrank_eq,← hSymm] at hr
  exact hr

#print axioms coefficient_losses_nonincrease452
#print axioms outside_projected_width452
end
end RectangularH3.FortyEight.SmallWide
