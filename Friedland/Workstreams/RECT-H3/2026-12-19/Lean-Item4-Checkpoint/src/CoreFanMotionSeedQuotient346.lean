import CoreFanMotionSeedNormalize341

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module
noncomputable section
variable {K H W : Type*} [Field K] [Fintype H] [DecidableEq H] [Fintype W]
  [DecidableEq W]

/-- The normalized relations are exactly the kernel of the original marks,
so the third Gale quotient is the original third factor, not another one. -/
theorem normalized_seed_gale_relation346 (Z : Matrix W (H ⊕ W) K)
    (hS : IsUnit (Z.submatrix _root_.id Sum.inr).det) :
    galeRelation (normalizedSeedGale341 Z) = LinearMap.ker Z.mulVecLin := by
  obtain ⟨_,hΓ,h0,_⟩ := normalized_seed_gale341 Z hS
  let Γ := normalizedSeedGale341 Z
  have hZ : Z.rank = Fintype.card W := by
    apply (Matrix.rank_le_card_height _).antisymm
    exact (rank_of_det_ne_zero (isUnit_iff_ne_zero.mp hS)).ge.trans
      (Matrix.rank_submatrix_le Z _root_.id Sum.inr)
  apply Submodule.eq_of_le_of_finrank_le
  · apply LinearMap.range_le_ker_iff.mpr
    rw [← Matrix.mulVecLin_mul, h0, Matrix.mulVecLin_zero]
  · change finrank K (LinearMap.ker Z.mulVecLin) ≤ Γ.transpose.rank
    rw [Matrix.rank_transpose,hΓ]
    have hz := LinearMap.finrank_range_add_finrank_ker Z.mulVecLin
    change Z.rank + _ = _ at hz
    rw [hZ, Module.finrank_pi,Fintype.card_sum] at hz
    omega

/-- The equivalence sends each quotient coordinate mark to its very same
original third coordinate column. -/
theorem normalized_seed_third_equiv346 (Z : Matrix W (H ⊕ W) K)
    (hS : IsUnit (Z.submatrix _root_.id Sum.inr).det) :
    ∃ E : galeThird (normalizedSeedGale341 Z) ≃ₗ[K] (W → K),
      ∀ i, E (galeMark (normalizedSeedGale341 Z) i) = Z.col i := by
  let Γ := normalizedSeedGale341 Z
  have h := normalized_seed_gale_relation346 Z hS
  have hZ : Z.rank = Fintype.card W := by
    apply (Matrix.rank_le_card_height _).antisymm
    exact (rank_of_det_ne_zero (isUnit_iff_ne_zero.mp hS)).ge.trans
      (Matrix.rank_submatrix_le Z _root_.id Sum.inr)
  have htop : LinearMap.range Z.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change Z.rank = _
    rw [hZ, Module.finrank_pi]
  let Q : galeThird Γ ≃ₗ[K] ((H ⊕ W → K) ⧸ LinearMap.ker Z.mulVecLin) :=
    Submodule.quotEquivOfEq _ _ h
  let E := Q.trans (Z.mulVecLin.quotKerEquivOfSurjective (LinearMap.range_eq_top.mp htop))
  refine ⟨E,fun i => ?_⟩
  change Z.mulVecLin (Pi.single i 1) = _
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]

#print axioms normalized_seed_gale_relation346
#print axioms normalized_seed_third_equiv346
end
end RectangularH3.Projective.MotionLift
