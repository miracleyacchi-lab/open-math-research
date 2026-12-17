import PaperPivotArc83

/-! A pivot arc satisfying the bordered-minor identities solves every
remaining row of the same original system. -/
namespace RectangularH3.Paper
open Matrix Polynomial
open scoped Polynomial
variable {K P F R J : Type*} [Field K] [Fintype P] [DecidableEq P] [Fintype F]

theorem schur_full_equations83 (A : Matrix P P K[X]) (B : Matrix P F K[X])
    (C₁ : Matrix R P K[X]) (D : Matrix R F K[X])
    (hd : A.det ≠ 0) (hSchur : A.det • D = C₁*A.adjugate*B)
    (p : Matrix P J K[X]) (q : Matrix F J K[X]) (h : A*p+B*q=0) :
    C₁*p+D*q=0 := by
  have h0 := congrArg (fun X => (C₁*A.adjugate)*X) h
  rw [Matrix.mul_add, ← Matrix.mul_assoc (C₁*A.adjugate) A p,
    Matrix.mul_assoc C₁ A.adjugate A, Matrix.adjugate_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, ← Matrix.mul_assoc, ← hSchur,
    Matrix.smul_mul, ← smul_add, Matrix.mul_zero] at h0
  apply Matrix.ext
  intro i j
  have he : A.det * (C₁*p+D*q) i j = 0 := congrArg (fun M : Matrix R J K[X] => M i j) h0
  exact (mul_eq_zero.mp he).resolve_left hd

theorem full_arc_realizes83 (A : Matrix P P K[X]) (B : Matrix P F K[X])
    (C₁ : Matrix R P K[X]) (D : Matrix R F K[X])
    (hA : (jet0Mat83 A).det ≠ 0) (hSchur : A.det • D = C₁*A.adjugate*B)
    (p₀ p₁ : Matrix P J K) (q₀ q₁ : Matrix F J K)
    (h0 : jet0Mat83 A*p₀ + jet0Mat83 B*q₀ = 0)
    (h1 : jet1Mat83 A*p₀ + jet0Mat83 A*p₁ +
        (jet1Mat83 B*q₀ + jet0Mat83 B*q₁) = 0) :
    ∃ p : Matrix P J K[X], ∃ q : Matrix F J K[X],
      A*p+B*q=0 ∧ C₁*p+D*q=0 ∧ jet0Mat83 p=p₀ ∧ jet1Mat83 p=p₁ ∧
      jet0Mat83 q=q₀ ∧ jet1Mat83 q=q₁ := by
  have hd : A.det ≠ 0 := by
    intro hz
    apply hA
    calc
      _ = (evalRingHom (0:K)) A.det := ((evalRingHom (0:K)).map_det A).symm
      _ = _ := by rw [hz,map_zero]
  obtain ⟨p,q,h,hp0,hp1,hq0,hq1⟩ := pivot_arc_realizes83 A B hA p₀ p₁ q₀ q₁ h0 h1
  exact ⟨p,q,h,schur_full_equations83 A B C₁ D hd hSchur p q h,hp0,hp1,hq0,hq1⟩

#print axioms full_arc_realizes83
end RectangularH3.Paper
