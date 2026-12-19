import CoreFanMotionThirdPivot316

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K J W V : Type*} [Field K] [Fintype J] [DecidableEq J]
  [Fintype W] [DecidableEq W]

/-- Return the actual original seed coordinates before testing its
Gram guard: constant change of third chart preserves the word exactly. -/
theorem restored_third_seed321
    (B : Matrix J J K) (P : Matrix W J K)
    (R : Matrix W J K) (T : Matrix V W K)
    (Z₀ : Matrix W J K) (C₀ : Matrix V W K)
    (S : Matrix W W K) (hB : IsUnit B.det) (hS : IsUnit S.det)
    (hR : R*B=P) (hZ : Z₀*B=S*P) (hT : T=C₀*S) :
    S*R=Z₀ ∧ T*S⁻¹=C₀ := by
  have h : (S*R)*B=Z₀*B := by rw [Matrix.mul_assoc,hR,hZ]
  refine ⟨?_,by rw [hT,Matrix.mul_nonsing_inv_cancel_right S C₀ hS]⟩
  calc
    S*R = ((S*R)*B)*B⁻¹ := (Matrix.mul_nonsing_inv_cancel_right B (S*R) hB).symm
    _ = (Z₀*B)*B⁻¹ := congrArg (fun M : Matrix W J K => M*B⁻¹) h
    _ = Z₀ := Matrix.mul_nonsing_inv_cancel_right B Z₀ hB

omit [Fintype J] [DecidableEq J] in
theorem restored_third_word321 (R : Matrix W J K) (T : Matrix V W K)
    (S : Matrix W W K) (hS : IsUnit S.det) :
    (T*S⁻¹)*(S*R)=T*R := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc S⁻¹ S R,Matrix.nonsing_inv_mul _ hS,Matrix.one_mul]

#print axioms restored_third_seed321
#print axioms restored_third_word321
end
end RectangularH3.Projective.MotionLift
