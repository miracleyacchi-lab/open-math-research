import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RectangularH3.Packet
open scoped BigOperators Matrix

/-- If selected physical columns read back as literal standard axes,
there is no need to certify a determinant. Decoding a column's physical
coordinate directly gives the coefficient for any receiver value. -/
theorem surjective_of_literal_coordinate_rows {K I J : Type*} [Semiring K]
    [Fintype J] [DecidableEq J] (A : Matrix I J K) (sel : I → J) (read : J → I)
    (hread : ∀ i, read (sel i) = i)
    (hA : ∀ i j, A i j = if j = sel i then 1 else 0) :
    Function.Surjective A.mulVec := by
  intro f
  refine ⟨fun j => f (read j), ?_⟩
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [hA, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hread]

#print axioms surjective_of_literal_coordinate_rows
end RectangularH3.Packet
