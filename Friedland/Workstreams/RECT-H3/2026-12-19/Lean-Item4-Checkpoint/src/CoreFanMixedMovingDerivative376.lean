import CoreFanMixedHessian374
import CoreFanMixedPairRows376

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section

variable {K V A C : Type*} [Field K] [Infinite K]
    [Fintype V] [Fintype A] [Fintype C]

/-- An actual moving-pair curve whose conormal derivative is projectively
zero gives the derivative pair test modulo the original pair-test image.
All hypotheses refer to the one polynomial curve. -/
theorem mixed_moving_pair_derivative376
    (Q : Matrix A V K[X]) (T : Matrix V C K[X])
    (e : K[X]) (he : e.eval 0≠0) (d : K)
    (hT : pCoeff 1 T=d • atParam T 0)
    (hMax : ∀ t, e.eval t≠0 → (atParam Q t*atParam T t).rank≤
      (atParam Q 0*atParam T 0).rank)
    (u : C → K) (hu : (atParam Q 0*atParam T 0) *ᵥ u=0) :
    (pCoeff 1 Q) *ᵥ (atParam T 0 *ᵥ u) ∈
        LinearMap.range (atParam Q 0*atParam T 0).mulVecLin := by
  let F := Q*T
  have hF (t : K) : atParam F t=atParam Q t*atParam T t := atParam_mul Q T t
  have hF1 : pCoeff 1 F=pCoeff 1 Q*atParam T 0+d • (atParam Q 0*atParam T 0) := by
    rw [show F=Q*T from rfl,pCoeff_mul_one,coeff_zero_matrix132,
      coeff_zero_matrix132,hT,Matrix.mul_smul]
  have hh := RectangularH3.FortyEight.SmallWide.ContactMotion340.polynomial_first_coeff_maps_relations132
    F e he (fun t ht => by rw [hF,hF]; exact hMax t ht)
  have hu' : u ∈ LinearMap.ker (atParam F 0).mulVecLin :=
    LinearMap.mem_ker.mpr (by rwa [Matrix.mulVecLin_apply,hF])
  have hc := hh hu'
  rw [Submodule.mem_comap,Matrix.mulVecLin_apply,hF,hF1,Matrix.add_mulVec,
    Matrix.smul_mulVec,hu,smul_zero,add_zero,← Matrix.mulVec_mulVec] at hc
  exact hc

end
end RectangularH3.Projective.MotionLift

namespace RectangularH3.FortyEight.SmallWide
open Matrix Polynomial LinearMap RectangularH3.Projective.MotionLift
noncomputable section

def movingPairPoly376 {a b c r : ℕ} (m v : Mark293 a b c r) (i : Fin r) :
    Matrix (PairArm300 a b) (Fin a × Fin b) ℂ[X] :=
  Matrix.of fun j p => match j with
    | .inl k => if p.1=k then markLine357 (m.y i p.2) (v.y i p.2) else 0
    | .inr k => if p.2=k then markLine357 (m.x i p.1) (v.x i p.1) else 0

theorem moving_pair_eval376 {a b c r : ℕ} (m v : Mark293 a b c r) (i : Fin r) (t : ℂ) :
    atParam (movingPairPoly376 m v i) t=fixedPairMatrix364 (affineMarks357 m v t) i := by
  ext (j|j) p <;>
    simp only [atParam,Matrix.map_apply,movingPairPoly376,fixedPairMatrix364,Matrix.of_apply,
      Matrix.transpose_apply,pairPoly300] <;>
    split_ifs <;> simp [markLine357,literalMarkPack294,affineMarks357] <;> ring

theorem moving_pair_coeff376 {a b c r : ℕ} (m v : Mark293 a b c r) (i : Fin r) :
    pCoeff 1 (movingPairPoly376 m v i)=fixedPairMatrix364 v i := by
  ext (j|j) p <;>
    simp only [pCoeff,Matrix.map_apply,movingPairPoly376,fixedPairMatrix364,Matrix.of_apply,
      Matrix.transpose_apply,pairPoly300] <;>
    split_ifs <;> simp [markLine357,literalMarkPack294]

theorem moving_pair_hessian376 {a b c r : ℕ} (v : Mark293 a b c r) (i : Fin r)
    (G : Fin a × Fin b → ℂ) :
    fixedPairMatrix364 v i *ᵥ G=mixedHess374 G *ᵥ pairMotion362 v i := by
  classical
  funext j
  cases j with
  | inl j =>
    rw [mixed_pair_left376]
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,mixedHess374,pairMotion362,mul_comm]
  | inr k =>
    rw [mixed_pair_right376]
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,mixedHess374,pairMotion362,mul_comm]

#print axioms moving_pair_hessian376
#print axioms RectangularH3.Projective.MotionLift.mixed_moving_pair_derivative376
end
end RectangularH3.FortyEight.SmallWide
