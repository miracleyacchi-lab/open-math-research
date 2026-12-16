import PacketCharts

/-!
# Polynomial correction of shared pivot relations

Fix a right inverse T only at the witness. The corrected marker matrix
lies in the true kernel everywhere and agrees with the original markers
at the witness. No division and no choice of pivots on a moving locus.
-/
namespace RectangularH3.Packet.Star
open Matrix MvPolynomial

noncomputable section
variable {I J K σ : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def fix {R : Type*} [CommRing R] (D : Matrix I J R) (T : Matrix J I R)
    (U : Matrix J K R) : Matrix J K R :=
  (D*T).det • U - T * (adjugate (D*T) * (D*U))

theorem fix_kernel {R : Type*} [CommRing R] (D : Matrix I J R) (T : Matrix J I R)
    (U : Matrix J K R) : D * fix D T U = 0 := by
  unfold fix
  rw [Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,sub_self]

theorem polynomial_fix (D : Matrix I J (MvPolynomial σ ℂ))
    (x : σ → ℂ) (U : Matrix J K ℂ)
    (hr : Function.Surjective (D.map (eval x)).mulVec)
    (hu : D.map (eval x) * U = 0) :
    ∃ W : Matrix J K (MvPolynomial σ ℂ), D * W = 0 ∧ W.map (eval x) = U := by
  obtain ⟨T,hT⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hr
  let T₀ := T.map (C : ℂ →+* MvPolynomial σ ℂ)
  let U₀ := U.map (C : ℂ →+* MvPolynomial σ ℂ)
  have hT₀ : T₀.map (eval x) = T := by ext; simp [T₀,Matrix.map_apply]
  have hU₀ : U₀.map (eval x) = U := by ext; simp [U₀,Matrix.map_apply]
  refine ⟨fix D T₀ U₀,fix_kernel _ _ _,?_⟩
  have hd : eval x (D*T₀).det = 1 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show D*T₀ = _ from rfl,
      Matrix.map_mul,hT₀,hT,Matrix.det_one]
  have hz : (T₀ * (adjugate (D*T₀) * (D*U₀))).map (eval x) = 0 := by
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,hU₀,hu,Matrix.mul_zero,Matrix.mul_zero]
  ext i j
  have hz' := congrArg (fun A => A i j) hz
  simp only [Matrix.map_apply,Matrix.zero_apply] at hz'
  simp only [fix,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,map_sub,map_mul,hd,one_mul,hz',sub_zero]
  exact congrArg (fun A => A i j) hU₀

end
#print axioms polynomial_fix
end RectangularH3.Packet.Star
