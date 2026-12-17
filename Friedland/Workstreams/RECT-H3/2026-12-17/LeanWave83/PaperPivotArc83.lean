import PaperJetMatrix83
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! Polynomial pivot-kernel sections realizing prescribed first jets.
The section remains in the genuine varying equations, not just their
linearization. -/
namespace RectangularH3.Paper
open Matrix Polynomial
open scoped Polynomial
variable {K P F J : Type*} [Field K] [Fintype P] [DecidableEq P] [Fintype F]

omit [Fintype F] in
theorem jet0_smul83 (d : K[X]) (A : Matrix F J K[X]) :
    jet0Mat83 (d • A) = d.eval 0 • jet0Mat83 A := by
  apply Matrix.ext
  intro i j
  exact eval_mul

omit [Fintype F] in
theorem jet1_smul83 (d : K[X]) (A : Matrix F J K[X]) :
    jet1Mat83 (d • A) = d.derivative.eval 0 • jet0Mat83 A + d.eval 0 • jet1Mat83 A := by
  apply Matrix.ext
  intro i j
  change (d*A i j).derivative.eval 0 =
    d.derivative.eval 0 * (A i j).eval 0 + d.eval 0 * (A i j).derivative.eval 0
  rw [derivative_mul, eval_add, eval_mul, eval_mul]

theorem pivot_left_cancel83 {A : Matrix P P K} (hA : A.det ≠ 0)
    {U V : Matrix P J K} (h : A*U=A*V) : U=V := by
  have hu := congrArg (fun M => A⁻¹ * M) h
  simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ (Ne.isUnit hA), Matrix.one_mul] using hu

theorem pivot_arc_realizes83 (A : Matrix P P K[X]) (B : Matrix P F K[X])
    (hA : (jet0Mat83 A).det ≠ 0)
    (p₀ p₁ : Matrix P J K) (q₀ q₁ : Matrix F J K)
    (h0 : jet0Mat83 A*p₀ + jet0Mat83 B*q₀ = 0)
    (h1 : jet1Mat83 A*p₀ + jet0Mat83 A*p₁ +
        (jet1Mat83 B*q₀ + jet0Mat83 B*q₁) = 0) :
    ∃ p : Matrix P J K[X], ∃ q : Matrix F J K[X],
      A*p+B*q=0 ∧ jet0Mat83 p=p₀ ∧ jet1Mat83 p=p₁ ∧
      jet0Mat83 q=q₀ ∧ jet1Mat83 q=q₁ := by
  let d := A.det
  let v := d.eval 0
  let w := d.derivative.eval 0
  have hv : v ≠ 0 := by
    change (evalRingHom (0 : K)) A.det ≠ 0
    exact fun hz => hA (((evalRingHom (0 : K)).map_det A).symm.trans hz)
  let f₀ : Matrix F J K := v⁻¹ • q₀
  let f₁ : Matrix F J K := v⁻¹ • (q₁-w • f₀)
  let f := affineMat83 f₀ f₁
  let q := d • f
  let p := -(A.adjugate * (B*f))
  obtain ⟨hf0,hf1⟩ := affine_jets83 f₀ f₁
  have hq0 : jet0Mat83 q=q₀ := by
    change jet0Mat83 (d • f) = q₀
    rw [jet0_smul83,hf0]
    change v • (v⁻¹ • q₀) = q₀
    rw [smul_smul,mul_inv_cancel₀ hv,one_smul]
  have hq1 : jet1Mat83 q=q₁ := by
    change jet1Mat83 (d • f) = q₁
    rw [jet1_smul83,hf0,hf1]
    change w • f₀ + v • (v⁻¹ • (q₁-w•f₀)) = q₁
    have he : v • (v⁻¹ • (q₁-w•f₀)) = q₁-w•f₀ := by
      rw [smul_smul,mul_inv_cancel₀ hv,one_smul]
    rw [he]
    abel
  have hfull : A*p+B*q=0 := by
    change A * -(A.adjugate * (B*f)) + B*(d • f)=0
    rw [Matrix.mul_neg,←Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_smul,neg_add_cancel]
  have hp0 : jet0Mat83 p=p₀ := by
    have h := congrArg jet0Mat83 hfull
    rw [jet0_add83,jet0_mul83,jet0_mul83,hq0] at h
    have hz : jet0Mat83 (0 : Matrix P J K[X]) = 0 := by
      apply Matrix.ext
      intro i j
      simp [jet0Mat83]
    rw [hz] at h
    exact pivot_left_cancel83 hA (add_right_cancel (h.trans h0.symm))
  have hp1 : jet1Mat83 p=p₁ := by
    have h := congrArg jet1Mat83 hfull
    rw [jet1_add83,jet1_mul83,jet1_mul83,hp0,hq0,hq1] at h
    have hz : jet1Mat83 (0 : Matrix P J K[X]) = 0 := by
      apply Matrix.ext; intro i j; simp [jet1Mat83]
    rw [hz] at h
    exact pivot_left_cancel83 hA (add_left_cancel (add_right_cancel (h.trans h1.symm)))
  exact ⟨p,q,hfull,hp0,hp1,hq0,hq1⟩

#print axioms pivot_arc_realizes83
end RectangularH3.Paper
