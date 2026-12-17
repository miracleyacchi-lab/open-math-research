import SmallWideLocalRows91
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.SmallWide
open Matrix Module
open scoped Matrix
variable {K J D V : Type*} [Field K] [Fintype J] [Fintype D] [DecidableEq J]

/-- At one original label, the regular and normalized derivative rows
can simultaneously attain an arbitrary matrix on the middle factor.
This uses the same source columns for all its test directions. -/
theorem linearVelocityRows_realize91 (t : J → K) (ht : Function.Injective t)
    (w : D → J → K) (hw : LinearIndependent K w) (hz : ∀ k, ∑ j, w k j = 0)
    (i : J) (Z : Matrix (Option D) V K) :
    ∃ Y : Matrix J V K, Matrix.of (linearVelocityRows91 t w i)*Y = Z := by
  classical
  let M : Matrix (Option D) J K := linearVelocityRows91 t w i
  have hi : LinearIndependent K Mᵀ.col := linearVelocityRows_independent91 t ht w hw hz i
  have hr : M.rank = Fintype.card (Option D) := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hi]
  have hs : Function.Surjective M.mulVec := by
    change Function.Surjective M.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change M.rank = _
    rw [hr, Module.finrank_fintype_fun_eq_card]
  choose y hy using fun v => hs (Z.col v)
  refine ⟨fun j v => y v j,?_⟩
  ext k v
  exact congrFun (hy v) k

#print axioms linearVelocityRows_realize91
end RectangularH3.SmallWide
