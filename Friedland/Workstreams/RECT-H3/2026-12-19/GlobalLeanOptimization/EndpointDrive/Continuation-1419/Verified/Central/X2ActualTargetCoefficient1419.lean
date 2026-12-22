import X2OwnerCofactorAction1328
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace RectangularH3.X2
open Matrix

variable {K N V C F : Type*} [Field K] [Fintype V]

/-- Lift each actual target column to coordinates on precisely its own bank. -/
theorem x2_actual_target_coefficient1419
    (B : Matrix N V K) (T : Matrix N C K)
    (h : ∀ j, T.col j ∈ LinearMap.range B.mulVecLin) :
    ∃ X : Matrix V C K, B * X = T := by
  classical
  choose x hx using h
  refine ⟨fun v c => x c v, ?_⟩
  ext i j
  exact congrFun (hx j) i

variable [Fintype F] [DecidableEq F]

/-- For the same original owner matrix, each prescribed intersection image admits
coefficient readback; the cofactor chart evaluates exactly, not up to scale. -/
theorem x2_actual_bank_coefficient1419
    (S : Matrix F F K) (hS : S.det ≠ 0) (J : Matrix N F K)
    (B : Matrix N V K) (e : C → F)
    (h : ∀ j, J.mulVec (S.col (e j)) ∈ LinearMap.range B.mulVecLin) :
    ∃ X : Matrix V C K,
      B * X = (S.det⁻¹ • (J * S)).submatrix id e ∧
      (S.det⁻¹ • (J * S)) * S.adjugate = J := by
  have hT (j : C) : ((S.det⁻¹ • (J * S)).submatrix id e).col j =
      S.det⁻¹ • J.mulVec (S.col (e j)) := rfl
  obtain ⟨X,hX⟩ := x2_actual_target_coefficient1419 B
    ((S.det⁻¹ • (J * S)).submatrix id e)
    (fun j => by rw [hT]; exact (LinearMap.range B.mulVecLin).smul_mem _ (h j))
  refine ⟨X,hX,?_⟩
  rw [Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_adjugate,Matrix.mul_smul,
    Matrix.mul_one,smul_smul,inv_mul_cancel₀ hS,one_smul]

#print axioms x2_actual_target_coefficient1419
#print axioms x2_actual_bank_coefficient1419
end RectangularH3.X2
