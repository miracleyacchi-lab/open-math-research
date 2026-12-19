import CoreFanMotionActualSeedWord532

namespace RectangularH3.Projective.MotionLift
open Matrix Polynomial
noncomputable section

/-- A polynomial support word can share the scalar first coefficient
of its cleared border without changing its actual projected velocity. -/
theorem motion_word_scale536 {K V R : Type*} [Field K]
    (W : Matrix V R K[X]) (W₀ v : Matrix V R K)
    (s t : K) (h₀ : atParam W 0=W₀) (h₁ : pCoeff 1 W=t • W₀+v) :
    ∃ N : Matrix V R K[X],
      atParam N 0=W₀ ∧ pCoeff 1 N=s • W₀+v ∧
      ∀ z, atParam N z = (1+(s-t)*z) • atParam W z := by
  let D : K[X] := 1+C (s-t)*X
  let N := D • W
  have hEval (z) : atParam N z = (1+(s-t)*z) • atParam W z := by
    ext i j
    simp [D,N,atParam]
  refine ⟨N,?_,?_,hEval⟩
  · rw [hEval,h₀,mul_zero,add_zero,one_smul]
  · ext i j
    have hW0 : (W i j).coeff 0=W₀ i j := by
      exact congrFun (congrFun ((coeff_zero_matrix132 W).trans h₀) i) j
    have hW1 : (W i j).coeff 1=t*W₀ i j+v i j := congrFun (congrFun h₁ i) j
    change (D * W i j).coeff 1=s*W₀ i j+v i j
    have hM : D * W i j = W i j + C (s-t)*(Polynomial.X*W i j) := by
      simp only [D,add_mul,one_mul,mul_assoc]
    have hX : (Polynomial.X * W i j).coeff 1=(W i j).coeff 0 :=
      Polynomial.coeff_X_mul (W i j) 0
    rw [hM,Polynomial.coeff_add,Polynomial.coeff_C_mul,hX,hW0,hW1]
    ring

#print axioms motion_word_scale536
end
end RectangularH3.Projective.MotionLift
