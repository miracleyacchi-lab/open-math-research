import X2PhysicalKernelPivot0203

namespace RectangularH3.X2
open Matrix
variable {K A L : Type*} [Field K] [Fintype L] [DecidableEq L]

/-- Fraction-free owner-coordinate chart. When the original coefficient
labels are permuted, permute all Source rows together. The freely scaled
Target frame then recovers precisely the reindexed original Ψ, rather
than Ψ up to a sign. This compensation does not change target planes. -/
theorem owner_cofactor_label_action1328
    (S : Matrix L L K) (T : Matrix A L K) (π : Equiv.Perm L) :
    let P := (1 : Matrix L L K).submatrix π.symm id
    let S' := S.submatrix π.symm id
    let T' := P.det⁻¹ • T
    P.det ≠ 0 ∧ T' * S'.adjugate = (T * S.adjugate).submatrix id π.symm := by
  intro P S' T'
  let Q := (1 : Matrix L L K).submatrix id π.symm
  have hPQ : P*Q=1 := by
    change (1 : Matrix L L K).submatrix π.symm id * (1 : Matrix L L K).submatrix id π.symm = 1
    rw [show (1 : Matrix L L K).submatrix π.symm id * (1 : Matrix L L K).submatrix id π.symm =
        ((1 : Matrix L L K)*(1 : Matrix L L K)).submatrix π.symm π.symm from
      Matrix.submatrix_mul_equiv _ _ π.symm (Equiv.refl L) π.symm]
    rw [Matrix.mul_one]
    exact Matrix.submatrix_one_equiv π.symm
  have hd : P.det ≠ 0 := by
    have h := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hS : S'=P*S := by
    unfold S' P
    rw [show (1 : Matrix L L K).submatrix π.symm id*S = ((1 : Matrix L L K)*S).submatrix π.symm id from
      Matrix.submatrix_mul_equiv _ _ π.symm (Equiv.refl L) id]
    rw [Matrix.one_mul]
  have hA : P.adjugate = P.det • Q := calc
    P.adjugate = P.adjugate*(P*Q) := by rw [hPQ,Matrix.mul_one]
    _ = (P.adjugate*P)*Q := by rw [Matrix.mul_assoc]
    _ = P.det • Q := by rw [Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  have hQ (U : Matrix A L K) : U*Q=U.submatrix id π.symm := by
    unfold Q
    rw [show U*(1 : Matrix L L K).submatrix id π.symm =
        (U*(1 : Matrix L L K)).submatrix id π.symm from
      Matrix.submatrix_mul_equiv _ _ id (Equiv.refl L) π.symm]
    rw [Matrix.mul_one]
  refine ⟨hd,?_⟩
  rw [hS,Matrix.adjugate_mul_distrib,hA]
  change (P.det⁻¹ • T)*(S.adjugate*(P.det • Q)) = _
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hd,one_smul,
    ← Matrix.mul_assoc,hQ]

#print axioms owner_cofactor_label_action1328
end RectangularH3.X2
