import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.PaperPencil
open Module LinearMap
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- V24 §7.50: a genuinely shared cell is mapped once, not copied
to two independently chosen values. The kernel is the actual
intersection of the two prescribed tangent spaces. -/
theorem paper_shared_quotient_cell_rank1338 (T₁ T₂ : Submodule ℂ V) :
    finrank ℂ (LinearMap.range (T₁.mkQ.prod T₂.mkQ)) +
      finrank ℂ (T₁ ⊓ T₂ : Submodule ℂ V) = finrank ℂ V := by
  have h := (T₁.mkQ.prod T₂.mkQ).finrank_range_add_finrank_ker
  have hk : LinearMap.ker (T₁.mkQ.prod T₂.mkQ) = T₁ ⊓ T₂ := by
    rw [LinearMap.ker_prod,Submodule.ker_mkQ,Submodule.ker_mkQ]
  have he := congrArg (fun S : Submodule ℂ V => finrank ℂ S) hk
  omega

/-- The exact deficit used in §7.50 for a crossed cell, under the
physical tangent and two-cell intersection dimensions (42),(44).
Here E+2-2L is Nat's valid order of subtraction. -/
theorem paper_shared_quotient_cell_cost1338
    (T₁ T₂ : Submodule ℂ V) (E L : ℕ)
    (hE : finrank ℂ V=E)
    (h₁ : finrank ℂ T₁=L) (h₂ : finrank ℂ T₂=L)
    (hcap : finrank ℂ (T₁⊓T₂ : Submodule ℂ V)=2) :
    2*L≤E+2 ∧
      finrank ℂ ((V ⧸ T₁) × (V ⧸ T₂)) -
      finrank ℂ (LinearMap.range (T₁.mkQ.prod T₂.mkQ)) = E+2-2*L := by
  have h := paper_shared_quotient_cell_rank1338 T₁ T₂
  have hQ₁ := T₁.finrank_quotient_add_finrank
  have hQ₂ := T₂.finrank_quotient_add_finrank
  have hs := Submodule.finrank_sup_add_finrank_inf_eq T₁ T₂
  have hb := Submodule.finrank_le (T₁ ⊔ T₂)
  rw [Module.finrank_prod]
  omega

/-- V24 (50), B₂: on one genuine shared input vector, evaluating both
conormal spaces loses exactly their intersection once.  The map is
definitionally the same one used in Higher's disjoint-cell result. -/
theorem paper_shared_conormal_cell_cost1338
    (A B : Submodule ℂ (Dual ℂ V)) :
    finrank ℂ (LinearMap.range
      (((A.subtype.coprod B.subtype).dualMap).comp
        (Module.evalEquiv ℂ V).toLinearMap)) +
      finrank ℂ (A⊓B : Submodule ℂ (Dual ℂ V)) = finrank ℂ A + finrank ℂ B := by
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.finrank_range_dualMap_eq_finrank_range,LinearMap.range_coprod]
  have hsup : A.subtype.range ⊔ B.subtype.range = A ⊔ B := by
    rw [Submodule.range_subtype,Submodule.range_subtype]
  have he := congrArg (fun S : Submodule ℂ (Dual ℂ V) => finrank ℂ S) hsup
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

#print axioms paper_shared_quotient_cell_rank1338
#print axioms paper_shared_quotient_cell_cost1338
#print axioms paper_shared_conormal_cell_cost1338
end
end RectangularH3.PaperPencil
