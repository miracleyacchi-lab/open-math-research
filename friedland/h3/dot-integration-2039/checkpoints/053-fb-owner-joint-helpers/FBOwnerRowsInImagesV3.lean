import FBOwnerPolynomialRowsV3
import Mathlib.LinearAlgebra.Matrix.ToLin

/- Exact replacement hinge for the native four-alias owner-image assertion:
   a private row may be an arbitrary actual sum of the two owner arms.
   This matrix theorem does not depend on common dx or synthetic normals. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K A B R E : Type*} [CommRing K]
variable [Fintype A] [Fintype B] [Fintype R]
variable [DecidableEq A] [DecidableEq B]

/-- The original literal owner ARM matrix may include arbitrary radial
    columns; use zero coefficients on all of them. The remaining columns
    are exactly e_i⊗y and x⊗f_j. -/
theorem ownerRow_in_arm_columns (M : Matrix (A×B) (R ⊕ (A⊕B)) K)
    (x : A→K) (y : B→K) (dx : A→K) (dy : B→K)
    (colA : ∀ k i, M k (.inr (.inl i)) = if k.1=i then y k.2 else 0)
    (colB : ∀ k j, M k (.inr (.inr j)) = if k.2=j then x k.1 else 0) :
    ∃ v : R⊕(A⊕B)→K, M.mulVec v = ownerRow x y dx dy := by
  classical
  let v : R⊕(A⊕B)→K := Sum.elim (fun _=>0) (Sum.elim dx dy)
  refine ⟨v,?_⟩
  funext k
  rcases k with ⟨a,b⟩
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,v,Sum.elim_inl,Sum.elim_inr,
    mul_zero,Finset.sum_const_zero,zero_add,colA,colB,ownerRow]
  have hA : (∑ i : A, (if a=i then y b else 0)*dx i)= y b*dx a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ ne
      simp [Ne.symm ne]
    · simp
  have hB : (∑ j : B, (if b=j then x a else 0)*dy j)=x a*dy b := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ ne
      simp [Ne.symm ne]
    · simp
  rw [hA,hB]
  ac_rfl

/-- Applying the true quotient transpose to an owner-arm vector places its
    row in the actual quotient owner image. -/
theorem projected_ownerRow_in_arm_columns
    (M : Matrix (A×B) (R⊕(A⊕B)) K) (N : Matrix (A×B) E K)
    (x : A→K) (y : B→K) (dx : A→K) (dy : B→K)
    (colA : ∀ k i, M k (.inr (.inl i))=if k.1=i then y k.2 else 0)
    (colB : ∀ k j, M k (.inr (.inr j))=if k.2=j then x k.1 else 0) :
    ∃ v : R⊕(A⊕B)→K, (N.transpose*M).mulVec v = N.transpose.mulVec (ownerRow x y dx dy) := by
  obtain ⟨v,h⟩ := ownerRow_in_arm_columns M x y dx dy colA colB
  refine ⟨v,?_⟩
  rw [←Matrix.mulVec_mulVec,h]

-- Actual quotient-row evaluation is the transpose applied to the row.
omit [DecidableEq A] [DecidableEq B] [Fintype R] in
theorem row_mul_eq_transpose_mulVec (P : Matrix R (A×B) K) (N : Matrix (A×B) E K) (i : R) :
    (fun j=> (P*N) i j) = N.transpose.mulVec (fun k=>P i k) := by
  funext j
  simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_comm]

#print axioms ownerRow_in_arm_columns
#print axioms projected_ownerRow_in_arm_columns
#print axioms row_mul_eq_transpose_mulVec
end RectangularH3.FBOriginalV24
