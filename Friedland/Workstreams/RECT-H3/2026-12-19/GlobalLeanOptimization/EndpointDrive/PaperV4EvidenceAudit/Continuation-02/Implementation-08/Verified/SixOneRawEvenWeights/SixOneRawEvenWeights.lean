import SixOneRawPivotPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.FirstAxes.SixOne
open MvPolynomial Matrix
open scoped BigOperators Matrix
noncomputable section
variable {G B : Type*} [Fintype B] [DecidableEq B]

def rawEvenWeight {n k l : ℕ} (s g₁ g₂ : G)
    (a : Fin (k+1) → B) (b : Fin (l+1) → B) (i : B)
    (nb : Fin (n+1) → B) (e : Fin n ≃ Fin k ⊕ Fin l) :
    Fin (n+1) → MvPolynomial (G × B × B) ℂ :=
  pivotCofactor ((rawFullPivotNumerator s g₁ g₂ a b i nb).submatrix e id)

/-- The cofactor of the denominator-cleared pivot is the old cofactor
multiplied by one factor per row, independent of the deleted column. -/
theorem rawPivot_cofactor_row_clear {n : ℕ}
    (A : Matrix (Fin n) (Fin (n+1)) ℂ) (t : Fin n → ℂ) :
    pivotCofactor (Matrix.diagonal t * A) = (∏ i,t i) • pivotCofactor A := by
  funext j
  have hminor : (Matrix.diagonal t * A).submatrix id j.succAbove =
      Matrix.diagonal t * (A.submatrix id j.succAbove) := by
    ext r c
    simp [Matrix.diagonal_mul]
  simp only [pivotCofactor,hminor,Matrix.det_mul,Matrix.det_diagonal,Pi.smul_apply,smul_eq_mul]
  ring

theorem rawEvenWeight_specializes {n k l : ℕ}
    (p : G × B × B → ℂ) (s g₁ g₂ : G)
    (a : Fin (k+1) → B) (b : Fin (l+1) → B) (i : B)
    (nb : Fin (n+1) → B) (e : Fin n ≃ Fin k ⊕ Fin l)
    (h₁ : eval p (rawOwnerFrame g₁).det ≠ 0)
    (h₂ : eval p (rawOwnerFrame g₂).det ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧
      eval p ∘ rawEvenWeight s g₁ g₂ a b i nb e =
        c • pivotCofactor ((actualFullPivotFromFrames p s g₁ g₂ a b i nb).submatrix e id) := by
  classical
  let t : Fin k ⊕ Fin l → ℂ := Sum.elim
    (fun _ => (eval p (rawOwnerFrame g₁).det)^2)
    (fun _ => (eval p (rawOwnerFrame g₂).det)^2)
  let A := actualFullPivotFromFrames p s g₁ g₂ a b i nb
  refine ⟨∏ r,t (e r), Finset.prod_ne_zero_iff.mpr (fun r _ => ?_), ?_⟩
  · rcases hr : e r with k|l
    · simpa only [t,hr,Sum.elim_inl] using pow_ne_zero 2 h₁
    · simpa only [t,hr,Sum.elim_inr] using pow_ne_zero 2 h₂
  · rw [rawEvenWeight, ← pivotCofactor_map _ (eval p), ← Matrix.submatrix_map]
    rw [rawFullPivot_readback p s g₁ g₂ a b i nb h₁ h₂]
    change pivotCofactor ((Matrix.diagonal t * A).submatrix e id) = _
    have he : (Matrix.diagonal t * A).submatrix e id =
        Matrix.diagonal (t ∘ e) * A.submatrix e id := by
      ext r c
      simp [Matrix.diagonal_mul]
    rw [he,rawPivot_cofactor_row_clear]
    rfl

/-- Compatibility with any local nonzero even-owner kernel witness. The
cofactor is defined once on the raw frame ring, not re-chosen per receiver. -/
theorem rawEvenWeight_agrees_local_line {n k l : ℕ}
    (p : G × B × B → ℂ) (s g₁ g₂ : G)
    (a : Fin (k+1) → B) (b : Fin (l+1) → B) (i : B)
    (nb : Fin (n+1) → B) (e : Fin n ≃ Fin k ⊕ Fin l)
    (h₁ : eval p (rawOwnerFrame g₁).det ≠ 0)
    (h₂ : eval p (rawOwnerFrame g₂).det ≠ 0)
    (hRank : Function.Surjective ((actualFullPivotFromFrames p s g₁ g₂ a b i nb).submatrix e id).mulVec)
    (w : Fin (n+1) → ℂ) (hw : w ≠ 0)
    (hker : ((actualFullPivotFromFrames p s g₁ g₂ a b i nb).submatrix e id).mulVec w = 0) :
    ∃ scale : ℂ, scale ≠ 0 ∧ eval p ∘ rawEvenWeight s g₁ g₂ a b i nb e = scale • w := by
  let A := (actualFullPivotFromFrames p s g₁ g₂ a b i nb).submatrix e id
  have hA : LinearIndependent ℂ fun r => A r :=
    Matrix.vecMul_injective_iff.mp (by
      have hRankA : Function.Surjective A.mulVec := hRank
      obtain ⟨M,hM⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hRankA
      intro x y hxy
      have hh := congrArg (fun v => M.vecMul v) hxy
      change M.vecMul (A.vecMul x) = M.vecMul (A.vecMul y) at hh
      simpa only [Matrix.vecMul_vecMul,hM,Matrix.vecMul_one] using hh)
  obtain ⟨_,hspan⟩ := pivotCofactor_spans A hA
  obtain ⟨d,hd⟩ := (hspan w).mp hker
  have hdn : d ≠ 0 := by intro he; exact hw (by simpa [he] using hd)
  obtain ⟨c,hc,h⟩ := rawEvenWeight_specializes p s g₁ g₂ a b i nb e h₁ h₂
  refine ⟨c*d⁻¹,mul_ne_zero hc (inv_ne_zero hdn),?_⟩
  rw [h,hd,smul_smul,mul_assoc,inv_mul_cancel₀ hdn,mul_one]
end
end RectangularH3.FirstAxes.SixOne
