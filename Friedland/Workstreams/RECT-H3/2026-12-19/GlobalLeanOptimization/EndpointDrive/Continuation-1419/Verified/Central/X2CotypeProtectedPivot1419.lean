import X2OwnerCofactorAction1328
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace RectangularH3.X2
open Matrix
variable {K N L I P Q : Type*} [Field K]
  [Fintype N] [DecidableEq N]

/-- The two protected banks stay literally unchanged on the original label
addresses. No relabel of the pivot indices or recomputation of its determinant
occurs; both banks can be embedded at once in the same owner chart. -/
theorem x2_cotype_protected_pivot1419
    (J : Matrix N L K) (p : P ↪ L) (pn : Q ↪ L)
    (π : Equiv.Perm L) (hp : ∀ i, π (p i) = p i)
    (hn : ∀ i, π (pn i) = pn i) (pick : N ↪ P ⊕ Q) :
    let Jr := J.submatrix id π.symm
    (Jr.submatrix id p = J.submatrix id p) ∧
    (Jr.submatrix id pn = J.submatrix id pn) ∧
    ((fromCols (Jr.submatrix id p) (Jr.submatrix id pn)).submatrix id pick).det =
      ((fromCols (J.submatrix id p) (J.submatrix id pn)).submatrix id pick).det := by
  intro Jr
  have h₁ : Jr.submatrix id p = J.submatrix id p := by
    ext i j
    change J i (π.symm (p j)) = J i (p j)
    rw [← hp j,Equiv.symm_apply_apply,hp j]
  have h₂ : Jr.submatrix id pn = J.submatrix id pn := by
    ext i j
    change J i (π.symm (pn j)) = J i (pn j)
    rw [← hn j,Equiv.symm_apply_apply,hn j]
  exact ⟨h₁,h₂,by rw [h₁,h₂]⟩

#print axioms x2_cotype_protected_pivot1419
end RectangularH3.X2
