import ResearchVerification.Friedland.RectH2.LoewnerNormal

/-! RECT-H2, 206ad431 §3.1: exact two-sided moment projection of the
original Laurent divided difference. The input is the actual factorized
slice A X B; no freely chosen projected normal entries are assumed. -/
namespace ResearchVerification.Friedland.RectH2.LaurentProjection

open Matrix
variable {I J K H U V : Type}

noncomputable def weight (a : J → ℂ) (b : K → ℂ) (M : Matrix J K ℂ) :
    Matrix J K ℂ := fun j k => a j*M j k*b k

noncomputable def laurentWeight (x : J → ℂ) (y : K → ℂ)
    (M : Matrix J K ℂ) : Matrix J K ℂ :=
  weight (fun j => x j^4) (fun _ => 1) M +
  weight (fun j => x j^3) y M +
  weight (fun j => x j^2) (fun k => y k^2) M +
  weight x (fun k => y k^3) M +
  weight (fun _ => 1) (fun k => y k^4) M +
  weight (fun j => (x j)⁻¹) (fun k => (y k)⁻¹) M

/-- On shared diagonal entries the slice vanishes. Thus the original
divided difference can be replaced by its Laurent polynomial identity
on the entire array, with no division-by-zero assumption on the diagonal. -/
theorem actual_weight (x : J → ℂ) (y : K → ℂ) (M : Matrix J K ℂ)
    (hx : ∀ j, x j ≠ 0) (hy : ∀ k, y k ≠ 0)
    (hdiag : ∀ j k, x j = y k → M j k = 0) :
    (fun j k => (((x j)^5-1/x j)-((y k)^5-1/y k))/(x j-y k)*M j k :
      Matrix J K ℂ) = laurentWeight x y M := by
  ext j k
  by_cases h : x j = y k
  · simp [laurentWeight,weight,hdiag j k h]
  · rw [LoewnerNormal.laurent_divided_diff (x j) (y k) (hx j) (hy k) h]
    simp only [laurentWeight,Matrix.add_apply,weight,one_mul,mul_one]
    field_simp [hx j,hy k]
    ring

theorem weight_eq [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (a : J → ℂ) (b : K → ℂ) (M : Matrix J K ℂ) :
    weight a b M = diagonal a * M * diagonal b := by
  ext j k
  simp only [weight,Matrix.mul_diagonal,Matrix.diagonal_mul]

theorem project_weight [Fintype J] [Fintype K] [Fintype U] [Fintype V]
    [DecidableEq J] [DecidableEq K]
    (P : Matrix I J ℂ) (A : Matrix J U ℂ) (X : Matrix U V ℂ)
    (B : Matrix V K ℂ) (Q : Matrix K H ℂ) (a : J → ℂ) (b : K → ℂ) :
    P * weight a b (A*X*B) * Q =
      (P*diagonal a*A)*X*(B*diagonal b*Q) := by
  rw [weight_eq]
  simp only [Matrix.mul_assoc]

/-- Four of the six Laurent terms vanish from the exact projection:
the constant and first moments vanish on both sides. The two survivors
are precisely the two actual insertion/projection products in §3.1. -/
theorem two_surviving_terms
    [Fintype J] [Fintype K] [Fintype U] [Fintype V]
    [DecidableEq J] [DecidableEq K]
    (P : Matrix I J ℂ) (A : Matrix J U ℂ) (X : Matrix U V ℂ)
    (B : Matrix V K ℂ) (Q : Matrix K H ℂ) (x : J → ℂ) (y : K → ℂ)
    (hL0 : P*A=0) (hL1 : P*diagonal x*A=0)
    (hR0 : B*Q=0) (hR1 : B*diagonal y*Q=0) :
    P*laurentWeight x y (A*X*B)*Q =
      (P*diagonal (fun j => x j^2)*A)*X*
        (B*diagonal (fun k => y k^2)*Q) +
      (P*diagonal (fun j => (x j)⁻¹)*A)*X*
        (B*diagonal (fun k => (y k)⁻¹)*Q) := by
  have h40 : P*weight (fun j => x j^4) (fun _ => 1) (A*X*B)*Q=0 := by
    rw [project_weight,Matrix.diagonal_one,Matrix.mul_one,hR0,Matrix.mul_zero]
  have h31 : P*weight (fun j => x j^3) y (A*X*B)*Q=0 := by
    rw [project_weight,hR1,Matrix.mul_zero]
  have h13 : P*weight x (fun k => y k^3) (A*X*B)*Q=0 := by
    rw [project_weight,hL1,Matrix.zero_mul,Matrix.zero_mul]
  have h04 : P*weight (fun _ => 1) (fun k => y k^4) (A*X*B)*Q=0 := by
    rw [project_weight,Matrix.diagonal_one,Matrix.mul_one,hL0,Matrix.zero_mul,Matrix.zero_mul]
  unfold laurentWeight
  simp only [Matrix.mul_add,Matrix.add_mul]
  rw [h40,h31,h13,h04]
  simp only [zero_add,add_zero,project_weight]

#print axioms actual_weight
#print axioms weight_eq
#print axioms project_weight
#print axioms two_surviving_terms
end ResearchVerification.Friedland.RectH2.LaurentProjection
