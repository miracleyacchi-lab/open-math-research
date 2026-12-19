import CoreFanMixedMovingDerivative376

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap RectangularH3.Projective.MotionLift
noncomputable section

theorem mixed_hess_bilinear_symm408 {a b : ℕ} (G : Fin a × Fin b → ℂ)
    (u v : PairArm300 a b → ℂ) :
    (mixedHess374 G *ᵥ u) ⬝ᵥ v=(mixedHess374 G *ᵥ v) ⬝ᵥ u := by
  have hm : (mixedHess374 G).transpose=mixedHess374 G := by
    ext (i|i) (j|j) <;> rfl
  have h := Matrix.dotProduct_transpose_mulVec (mixedHess374 G) u v
  rw [hm] at h
  exact (dotProduct_comm _ _).trans (h.symm.trans (dotProduct_comm _ _))

/-- Differentiate the literal pair annihilation on a section of the
labelled outer intersection. Mixed radical vanishing implies the
normal first jet annihilates the original contact vector. -/
theorem contact_pair_zero_jet408 {a b c r : ℕ}
    (m v : Mark293 a b c r) (i : Fin r)
    (V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ))
    (η : PairArm300 a b → ℂ)
    (hV : movingPairPoly376 m v i * V=0)
    (hMix : (mixedHess374 ((atParam V 0).col ()) *ᵥ η) ⬝ᵥ pairMotion362 v i=0) :
    (pCoeff 1 V).col () ⬝ᵥ (literalPairMatrix362 m i *ᵥ η)=0 := by
  have h := congrArg (pCoeff 1) hV
  rw [pCoeff_mul_one,coeff_zero_matrix132,coeff_zero_matrix132,
    moving_pair_coeff376,moving_pair_eval376] at h
  have hm : affineMarks357 m v 0=m := by cases m; simp [affineMarks357]
  rw [hm] at h
  have hv := congrArg (fun M : Matrix (PairArm300 a b) Unit ℂ => M.col ()) h
  change fixedPairMatrix364 v i *ᵥ (atParam V 0).col () +
    fixedPairMatrix364 m i *ᵥ (pCoeff 1 V).col () = 0 at hv
  have hs := congrArg (fun f : PairArm300 a b → ℂ => f ⬝ᵥ η) hv
  rw [add_dotProduct,zero_dotProduct,moving_pair_hessian376,
    mixed_hess_bilinear_symm408 _ _ η,hMix,zero_add] at hs
  have hp : (literalPairMatrix362 m i).transpose = fixedPairMatrix364 m i := rfl
  have ht := Matrix.dotProduct_transpose_mulVec (literalPairMatrix362 m i) η
    ((pCoeff 1 V).col ())
  rw [hp,dotProduct_comm η,hs] at ht
  exact ht.symm

#print axioms contact_pair_zero_jet408
end
end RectangularH3.FortyEight.SmallWide
