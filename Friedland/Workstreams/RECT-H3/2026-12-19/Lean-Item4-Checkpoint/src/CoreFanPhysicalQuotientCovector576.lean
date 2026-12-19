import CoreFanHigherGramQuotient567

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section

def completedRecordLift576 {J Q : Type} [Fintype J] [Fintype Q]
    (A : Matrix (J ⊕ Q) (J ⊕ Q) ℂ) :
    (Q → ℂ) →ₗ[ℂ] (J ⊕ Q → ℂ) :=
  A.mulVecLin.comp ((LinearEquiv.sumPiEquivProdPi ℂ J Q (fun _ => ℂ)).symm.toLinearMap.comp
    (LinearMap.inr ℂ (J → ℂ) (Q → ℂ)))

theorem completed_record_lift_right_inv576 {J Q : Type} [Fintype J] [Fintype Q]
    [DecidableEq J] [DecidableEq Q]
    (A : Matrix (J ⊕ Q) (J ⊕ Q) ℂ) (hA : IsUnit A.det) :
    ((fanQuotientTail348 A⁻¹).mulVecLin).comp (completedRecordLift576 A)=LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  change ((fanQuotientTail348 A⁻¹).mulVecLin (A *ᵥ Sum.elim 0 v)) i=v i
  have h (u : J ⊕ Q → ℂ) : ((fanQuotientTail348 A⁻¹).mulVecLin u) i=(A⁻¹ *ᵥ u) (.inr i) := rfl
  rw [h]
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hA,Matrix.one_mulVec]
  rfl

/-- Pull a raw annihilator back to the physical quotient by reading it
on the actual complementary columns, then recover the same functional. -/
theorem radial_quotient_covector_read576 {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (M : V →ₗ[ℂ] W) (L : W →ₗ[ℂ] V) (hL : M.comp L=LinearMap.id)
    (z : Module.Dual ℂ V) (hz : z∈(ker M).dualAnnihilator) :
    M.dualMap (z.comp L)=z := by
  ext v
  have hv : v-L (M v)∈ker M := by
    apply mem_ker.mpr
    rw [map_sub,show M (L (M v))=M v from LinearMap.congr_fun hL (M v),sub_self]
  have hn := (Submodule.mem_dualAnnihilator _).mp hz _ hv
  rw [map_sub,sub_eq_zero] at hn
  exact hn.symm

theorem completed_record_covector_read576 {J Q : Type} [Fintype J] [Fintype Q]
    [DecidableEq J] [DecidableEq Q]
    (A : Matrix (J ⊕ Q) (J ⊕ Q) ℂ) (hA : IsUnit A.det)
    (z : Module.Dual ℂ (J ⊕ Q → ℂ))
    (hz : z∈(range (A.submatrix _root_.id Sum.inl).mulVecLin).dualAnnihilator) :
    (fanQuotientTail348 A⁻¹).mulVecLin.dualMap (z.comp (completedRecordLift576 A))=z := by
  apply radial_quotient_covector_read576 _ _ (completed_record_lift_right_inv576 A hA) z
  rwa [(completed_record_quotient567 A hA).2]

#print axioms completed_record_covector_read576
end
end RectangularH3.FortyEight.SmallWide
