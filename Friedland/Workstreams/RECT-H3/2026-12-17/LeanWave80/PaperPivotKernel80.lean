import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Rational pivot chart for the complete kernel, not merely a family of
solutions. The sole denominator is the determinant of the chosen pivot. -/
namespace RectangularH3.Paper
open Matrix
open scoped Matrix
variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J]

def freePivot80 (A : Matrix I I K) (B : Matrix I J K) (v : J → K) : I → K :=
  A.det⁻¹ • (-(A.adjugate *ᵥ (B *ᵥ v)))

theorem pivot_chart_iff80 (A : Matrix I I K) (B : Matrix I J K)
    (h : A.det ≠ 0) (u : I → K) (v : J → K) :
    A *ᵥ u + B *ᵥ v = 0 ↔ u = freePivot80 A B v := by
  constructor
  · intro k
    have hk := congrArg (fun y => A.adjugate *ᵥ y) k
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hk
    have hd : A.det • u = -(A.adjugate *ᵥ (B *ᵥ v)) :=
      eq_neg_of_add_eq_zero_left hk
    rw [freePivot80, ← hd, smul_smul, inv_mul_cancel₀ h, one_smul]
  · rintro rfl
    rw [freePivot80, Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, smul_neg,
        smul_smul, inv_mul_cancel₀ h, one_smul, neg_add_cancel]

theorem pivot_chart_existsUnique80 (A : Matrix I I K) (B : Matrix I J K)
    (h : A.det ≠ 0) (v : J → K) :
    ∃! u, A *ᵥ u + B *ᵥ v = 0 := by
  refine ⟨freePivot80 A B v, (pivot_chart_iff80 A B h _ v).mpr rfl, ?_⟩
  exact fun u hu => (pivot_chart_iff80 A B h u v).mp hu

#print axioms pivot_chart_iff80
#print axioms pivot_chart_existsUnique80
end RectangularH3.Paper
