import X2OwnerCofactorAction1328
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace RectangularH3.X2
open Matrix

variable {K F A B C : Type*} [CommRing K]
  [Fintype A] [Fintype F] [DecidableEq F]

/-- Actual guarded source frame uses the same W-frame in its first block and
inside the slope-adjusted W′-block. The vector d is the cleared, basic-supported
star diagonal, not a new free list of entries of the second block. -/
def cotypeSource1419 (W : Matrix F A K) (coeff : Matrix A B K)
    (d : F → K) (E : Matrix F C K) : Matrix F (A ⊕ B ⊕ C) K :=
  fromCols W (fromCols (diagonal d * (W * coeff)) E)

/-- Reindex actual source parameters in their original labels, retaining the
coefficient entries on W and obtaining exactly the reindexed physical frame. -/
theorem x2_cotype_source_action1419
    (W : Matrix F A K) (coeff : Matrix A B K) (d : F → K)
    (E : Matrix F C K) (π : Equiv.Perm F) :
    cotypeSource1419 (W.submatrix π.symm id) coeff (d ∘ π.symm)
      (E.submatrix π.symm id) = (cotypeSource1419 W coeff d E).submatrix π.symm id := by
  ext i j
  rcases j with (j|(j|j))
  · rfl
  · change (diagonal (d ∘ π.symm) * (W.submatrix π.symm id * coeff)) i j =
      (diagonal d * (W*coeff)) (π.symm i) j
    rw [Matrix.diagonal_mul,Matrix.diagonal_mul]
    rfl
  · rfl

#print axioms x2_cotype_source_action1419
end RectangularH3.X2
