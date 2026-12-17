import ProjectiveActualStoppedMarker140

/-! Entrywise first variation of the literal three-arm Jacobian.
The three tests are the two horizontal tangent equations and the
radial equation, with the mixed terms supplied by the actual factors. -/
namespace RectangularH3.Projective
open Matrix LinearMap Polynomial
noncomputable section

variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] in
theorem actualPolynomialJacobian_first140
    (x dx : I → A → K) (y dy : I → B → K) (z dz : I → C → K) :
    pCoeff 1 (actualPolynomialJacobian140 x dx y dy z dz) =
      (actualJacobian139 dx y z-actualJacobian139 0 y z) +
      (actualJacobian139 x dy z-actualJacobian139 x 0 z) +
      (actualJacobian139 x y dz-actualJacobian139 x y 0) := by
  have hstrip : (Finset.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0,1),(1,0)} := by decide
  ext ⟨i,a⟩ ⟨⟨j,k⟩,l⟩
  rcases a with a | (a|a) <;>
    simp only [pCoeff, actualPolynomialJacobian140, actualJacobian139,
      Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Pi.zero_apply] <;>
    split_ifs <;>
    simp [affineCoordinate140, Polynomial.coeff_mul, hstrip] <;> ring

def actualFirstOrderEquations140
    (x dx : I → A → K) (y dy : I → B → K) (z dz : I → C → K)
    (f g : Matrix ((A × B) × C) Unit K) : Prop :=
  (∀ i a, (∑ b : B, ∑ c : C,
      ((dy i b*z i c + y i b*dz i c)*f ((a,b),c) () +
       y i b*z i c*g ((a,b),c) ())) = 0) ∧
  (∀ i b, (∑ a : A, ∑ c : C,
      ((dx i a*z i c + x i a*dz i c)*f ((a,b),c) () +
       x i a*z i c*g ((a,b),c) ())) = 0) ∧
  (∀ i c, (∑ a : A, ∑ b : B,
      ((dx i a*y i b + x i a*dy i b)*f ((a,b),c) () +
       x i a*y i b*g ((a,b),c) ())) = 0)

omit [Infinite K] [Fintype I] in
theorem actual_first_order_equations_supplied140
    (x dx : I → A → K) (y dy : I → B → K) (z dz : I → C → K)
    (f g : Matrix ((A × B) × C) Unit K)
    (h : actualFirstOrderEquations140 x dx y dy z dz f g) :
    pCoeff 1 (actualPolynomialJacobian140 x dx y dy z dz)*f+
        actualJacobian139 x y z*g=0 := by
  classical
  ext ⟨i,j⟩ w
  cases w
  rcases j with j | (j | j)
  · have hh := h.1 i j
    simp only [actualPolynomialJacobian_first140, Matrix.add_mul, Matrix.sub_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply,
      Fintype.sum_prod_type, actualJacobian139, Matrix.of_apply, Pi.zero_apply, zero_mul,
      mul_zero, ite_mul]
    simpa [add_mul, Finset.sum_add_distrib, add_assoc] using hh
  · have hh := h.2.1 i j
    simp only [actualPolynomialJacobian_first140, Matrix.add_mul, Matrix.sub_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply,
      Fintype.sum_prod_type, actualJacobian139, Matrix.of_apply, Pi.zero_apply, zero_mul,
      mul_zero, ite_mul]
    simpa [add_mul, Finset.sum_add_distrib, add_assoc] using hh
  · have hh := h.2.2 i j
    simp only [actualPolynomialJacobian_first140, Matrix.add_mul, Matrix.sub_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply,
      Fintype.sum_prod_type, actualJacobian139, Matrix.of_apply, Pi.zero_apply, zero_mul,
      mul_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simpa [add_mul, Finset.sum_add_distrib, add_assoc] using hh

#print axioms actualPolynomialJacobian_first140
#print axioms actual_first_order_equations_supplied140
end
end RectangularH3.Projective
