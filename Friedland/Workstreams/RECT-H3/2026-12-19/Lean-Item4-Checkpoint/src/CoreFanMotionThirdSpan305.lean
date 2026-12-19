import CoreFanMotionThird292

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module
noncomputable section
variable {K H R V : Type*} [Field K] [Fintype H] [Fintype R] [DecidableEq R]

/-- The span of original labelled word columns equals the conormal
image in the literal third quotient; no independent choice of marks. -/
theorem actual_quotient_word_span305
    (Γ : Matrix H R K) (M : Matrix V R K)
    (T : galeThird Γ →ₗ[K] (V → K))
    (h : ∀ i v, T (galeMark Γ i) v=M v i) :
    LinearMap.range M.mulVecLin=LinearMap.range T := by
  have hc : T.comp (galeRelation Γ).mkQ=M.mulVecLin := by
    apply (Pi.basisFun K R).ext
    intro i
    rw [Pi.basisFun_apply,LinearMap.comp_apply]
    change T (galeMark Γ i)=M.mulVecLin (Pi.single i 1)
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
    exact funext (h i)
  rw [← hc,LinearMap.range_comp,LinearMap.range_eq_top.mpr (galeRelation Γ).mkQ_surjective,
    Submodule.map_top]

#print axioms actual_quotient_word_span305
end
end RectangularH3.Projective.MotionLift
