import X2OwnerCofactorAction1328
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace RectangularH3.X2
open Matrix

variable {K N V₁ V₂ V₃ C₁ C₂ C₃ : Type*} [Field K]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]

/-- Free target coefficients on the actual Next/Out intersection
generators and the actual full owner bank. No target frame entries
outside these generator images are introduced. -/
def cotypeTarget1419 (Nxt : Matrix N V₁ K) (Out : Matrix N V₂ K)
    (Own : Matrix N V₃ K) (X : Matrix V₁ C₁ K) (Y : Matrix V₂ C₂ K) (Z : Matrix V₃ C₃ K) :
    Matrix N (C₁ ⊕ C₂ ⊕ C₃) K :=
  fromCols (Nxt*X) (fromCols (Out*Y) (Own*Z))

private theorem cotype_target_scale1419 (c : K)
    (Nxt : Matrix N V₁ K) (Out : Matrix N V₂ K)
    (Own : Matrix N V₃ K) (X : Matrix V₁ C₁ K) (Y : Matrix V₂ C₂ K) (Z : Matrix V₃ C₃ K) :
    cotypeTarget1419 Nxt Out Own (c • X) (c • Y) (c • Z) =
      c • cotypeTarget1419 Nxt Out Own X Y Z := by
  unfold cotypeTarget1419
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul]
  ext i q
  rcases q with (q|(q|q)) <;> rfl

variable [Fintype C₁] [Fintype C₂] [Fintype C₃]
  [DecidableEq C₁] [DecidableEq C₂] [DecidableEq C₃]

/-- Exact reindexing in the same generator-constrained target chart:
rescale the coefficient *variables* on each of the fixed three banks.
This supplies the target half of eligible-chart hInv. The separate
Source-row/slope/mark transport and whole guard still have to be checked. -/
theorem cotype_target_eligible_action1419
    (Nxt : Matrix N V₁ K) (Out : Matrix N V₂ K)
    (Own : Matrix N V₃ K) (X : Matrix V₁ C₁ K) (Y : Matrix V₂ C₂ K) (Z : Matrix V₃ C₃ K)
    (S : Matrix (C₁ ⊕ C₂ ⊕ C₃) (C₁ ⊕ C₂ ⊕ C₃) K)
    (π : Equiv.Perm (C₁ ⊕ C₂ ⊕ C₃)) :
    let P := (1 : Matrix (C₁ ⊕ C₂ ⊕ C₃) (C₁ ⊕ C₂ ⊕ C₃) K).submatrix π.symm id
    let S' := S.submatrix π.symm id
    P.det ≠ 0 ∧
    cotypeTarget1419 Nxt Out Own (P.det⁻¹ • X) (P.det⁻¹ • Y) (P.det⁻¹ • Z) *
      S'.adjugate = (cotypeTarget1419 Nxt Out Own X Y Z * S.adjugate).submatrix id π.symm := by
  intro P S'
  rw [cotype_target_scale1419]
  exact owner_cofactor_label_action1328 S (cotypeTarget1419 Nxt Out Own X Y Z) π

#print axioms cotype_target_eligible_action1419
end RectangularH3.X2
