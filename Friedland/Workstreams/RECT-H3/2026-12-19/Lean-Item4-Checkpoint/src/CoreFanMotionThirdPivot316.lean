import CoreFanMotionGaleArc291

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K J W V : Type*} [Field K] [Fintype J] [DecidableEq J] [Fintype W]

/-- In one fixed complementary frame, every true word descends by the
same third-axis quotient matrix. Its denominator is the frame determinant. -/
theorem genuine_third_pivot_readout316 (B : Matrix J J K)
    (Q : Matrix W J K) (T : Matrix V W K) (F : Matrix V J K)
    (hD : B.det≠0) (h : F*B=T*Q) :
    let R := B.det⁻¹ • (Q*B.adjugate)
    R*B=Q ∧ T*R=F := by
  dsimp only
  have hR : (B.det⁻¹ • (Q*B.adjugate))*B=Q := by
    rw [Matrix.smul_mul,Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,
      Matrix.mul_one,smul_smul,inv_mul_cancel₀ hD,one_smul]
  refine ⟨hR,?_⟩
  have hp : ((T*(B.det⁻¹ • (Q*B.adjugate)))-F)*B=0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc,hR,h,sub_self]
  have hlast (M : Matrix V J K) (hm : M*B=0) : M=0 := by
    have h := congrArg (fun N : Matrix V J K => N*B.adjugate) hm
    rw [Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one,
      Matrix.zero_mul] at h
    have HH := congrArg (fun N : Matrix V J K => B.det⁻¹ • N) h
    rw [smul_smul,inv_mul_cancel₀ hD,one_smul,smul_zero] at HH
    exact HH
  exact sub_eq_zero.mp (hlast _ hp)

theorem genuine_third_pivot_arc316 (B : Matrix J J K[X])
    (Q : Matrix W J K) (hD : (atParam B 0).det≠0) :
    let d := B.det
    let R := Q.map Polynomial.C * B.adjugate
    d.eval 0≠0 ∧
      ∀ t : K, d.eval t≠0 → ∀ T : Matrix V W K, ∀ F : Matrix V J K,
        F*atParam B t=T*Q →
          ((d.eval t)⁻¹ • atParam R t)*atParam B t=Q ∧
          T*((d.eval t)⁻¹ • atParam R t)=F := by
  dsimp only
  refine ⟨by rwa [eval_det],fun t ht T F h => ?_⟩
  rw [eval_det] at ht ⊢
  rw [atParam_mul,atParam_const,show atParam B.adjugate t=(atParam B t).adjugate
    from RingHom.map_adjugate (Polynomial.evalRingHom t) B]
  exact genuine_third_pivot_readout316 _ Q T F ht h

#print axioms genuine_third_pivot_arc316
end
end RectangularH3.Projective.MotionLift
