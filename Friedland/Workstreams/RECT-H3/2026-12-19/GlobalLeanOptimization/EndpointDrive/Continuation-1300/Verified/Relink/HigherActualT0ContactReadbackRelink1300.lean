import HigherActualT0JoinedKernelRelink1300

namespace RectangularH3.LowDeficit
open RectangularH3.FiveCorePoles.Cotangent Module
open scoped BigOperators

variable {I U Y W : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup W] [Module ℂ W]

/-- The two pair-derivative arms at the fixed literal mark e_i⊗y.
The first and second entries are the original core and scalar arrays. -/
def higher_t0_pair_tangent (i : I) (y : Y) (x : I → ℂ) (u : U) (v : Y) :
    (I → U) × (I → Y) :=
  (thirdPureRow (Pi.single i 1) u,
    thirdPureRow (Pi.single i 1) v + thirdPureRow x y)

/-- Same marked point, same actual quotient P: derive the full
projected derivative, not independent row/column image choices. -/
theorem higher_t0_pair_tangent_eval
    (F : I → U →ₗ[ℂ] W) (C : I → Y →ₗ[ℂ] W)
    (i : I) (y : Y) (x : I → ℂ) (u : U) (v : Y) :
    higher_t0_quotient F C (higher_t0_pair_tangent i y x u v) =
      F i u + (C i v + ∑ j, x j • C j y) := by
  change higherRowSum F (thirdPureRow (Pi.single i 1) u) +
    higherRowSum C (thirdPureRow (Pi.single i 1) v + thirdPureRow x y) = _
  rw [map_add,higherRowSum_pure,higherRowSum_pure,higherRowSum_pure]
  simp only [Pi.single_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The actual conormal of the selected, lifted pair tangent at the
literal mark. The cross condition uses the one entry C_j(y), exactly
the same entry as obtained from the other selected row. -/
theorem higher_t0_actual_contact_iff
    (F : I → U →ₗ[ℂ] W) (C : I → Y →ₗ[ℂ] W) (i : I) (y : Y)
    (ell : W →ₗ[ℂ] ℂ) :
    (∀ x u v, ell (higher_t0_quotient F C (higher_t0_pair_tangent i y x u v)) = 0) ↔
      (∀ u, ell (F i u) = 0) ∧ (∀ v, ell (C i v) = 0) ∧ ∀ j, ell (C j y) = 0 := by
  simp_rw [higher_t0_pair_tangent_eval]
  constructor
  · intro h
    refine ⟨fun u => ?_,fun v => ?_,fun j => ?_⟩
    · simpa using h 0 u 0
    · simpa using h 0 0 v
    · simpa [Pi.single_apply,ite_smul] using h (Pi.single j 1) 0 0
  · rintro ⟨hF,hrow,hcol⟩ x u v
    rw [map_add,map_add,hF,hrow,map_sum]
    simp [map_smul,hcol]

/-- Literal shared cell readback from both actual marked derivative
domains. No quotient representatives are changed across the two views. -/
theorem higher_t0_same_crossed_cell
    (F : I → U →ₗ[ℂ] W) (C : I → Y →ₗ[ℂ] W) (i j : I) (yi yj : Y) :
    higher_t0_quotient F C (higher_t0_pair_tangent i yi 0 0 yj) = C i yj ∧
    higher_t0_quotient F C (higher_t0_pair_tangent j yj (Pi.single i 1) 0 0) = C i yj := by
  constructor <;> rw [higher_t0_pair_tangent_eval]
  · simp
  · simp [Pi.single_apply,ite_smul]

#print axioms higher_t0_actual_contact_iff
#print axioms higher_t0_same_crossed_cell
end RectangularH3.LowDeficit
