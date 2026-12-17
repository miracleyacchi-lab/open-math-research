import OuterNearReceiverPivots57
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.PaperOuter44.Receiver
open Matrix Module
variable {F O R : Type} [Field F] [Fintype O] [Fintype R]
    [DecidableEq O] [DecidableEq R]

omit [DecidableEq O] [DecidableEq R] in
/-- Restriction to independent actual owner rows is onto. -/
theorem owner_coordinates_onto (A : Matrix O (O ⊕ R) F)
    (ind : LinearIndependent F A.row) : Function.Surjective A.mulVec := by
  change Function.Surjective A.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank, ind.rank_matrix, Module.finrank_pi]

/-- The quotient-row map is evaluated only on probes annihilating the
owner rows. Choose probe columns, not formal replacement rows. -/
theorem actual_pivots (M : Matrix (O ⊕ R) (O ⊕ R) F)
    (ind : LinearIndependent F (M.submatrix Sum.inl id).row)
    (onto : ∀ y : R → F, ∃ x : (O ⊕ R) → F,
      (M.submatrix Sum.inl id).mulVec x = 0 ∧
      (M.submatrix Sum.inr id).mulVec x = y) :
    ∃ T : Matrix (O ⊕ R) (O ⊕ R) F,
      (M*T).toBlocks₁₂=0 ∧ (M*T).toBlocks₁₁=1 ∧ (M*T).toBlocks₂₂=1 := by
  classical
  choose p hp using fun i : O =>
    owner_coordinates_onto (M.submatrix Sum.inl id) ind (Pi.single i (1 : F))
  choose q hq0 hq1 using fun j : R => onto (Pi.single j (1 : F))
  let T : Matrix (O ⊕ R) (O ⊕ R) F :=
    Matrix.of fun k j => Sum.elim (fun i => p i k) (fun i => q i k) j
  refine ⟨T,?_,?_,?_⟩
  · ext i j
    change ((M.submatrix Sum.inl id).mulVec (q j)) i = 0
    exact congrFun (hq0 j) i
  · ext i j
    change ((M.submatrix Sum.inl id).mulVec (p j)) i = (1 : Matrix O O F) i j
    rw [congrFun (hp j) i]
    by_cases h : i=j <;> simp [Matrix.one_apply,h]
  · ext i j
    change ((M.submatrix Sum.inr id).mulVec (q j)) i = (1 : Matrix R R F) i j
    rw [congrFun (hq1 j) i]
    by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem det_of_actual_owner_and_quotient (M : Matrix (O ⊕ R) (O ⊕ R) F)
    (ind : LinearIndependent F (M.submatrix Sum.inl id).row)
    (onto : ∀ y : R → F, ∃ x : (O ⊕ R) → F,
      (M.submatrix Sum.inl id).mulVec x = 0 ∧
      (M.submatrix Sum.inr id).mulVec x = y) : M.det ≠ 0 := by
  obtain ⟨T,hz,ho,hq⟩ := actual_pivots M ind onto
  exact det_of_owner_quotient_pivots M T hz (by rw [ho,det_one]; exact one_ne_zero)
    (by rw [hq,det_one]; exact one_ne_zero)

#print axioms det_of_actual_owner_and_quotient
end RectangularH3.PaperOuter44.Receiver
