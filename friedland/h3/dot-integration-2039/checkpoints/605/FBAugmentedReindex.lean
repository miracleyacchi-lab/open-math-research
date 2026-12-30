import Mathlib.LinearAlgebra.Matrix.ToLin

/- Actual coordinate reindexing only: a physical local augmented map stays
   onto after bijective renaming of rows/columns/direction labels.
   No independent source/receiver copies are manufactured. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K N U P D H N' U' P' D' H':Type*} [CommRing K]
variable [Fintype N] [Fintype U] [Fintype P] [Fintype D] [Fintype H]
variable [Fintype N'] [Fintype U'] [Fintype P'] [Fintype D'] [Fintype H']

/-- Literal product preserved by the same intermediate coordinate
    bijection on both factors. -/
theorem product_reindex_actual (r:N'≃N) (m:U'≃U) (c:D'≃D)
    (A:Matrix N U K) (B:Matrix U D K) :
    A.submatrix r m * B.submatrix m c=(A*B).submatrix r c := by
  classical
  ext i j
  change (∑ k:U',A (r i) (m k)*B (m k) (c j))=∑ k:U,A (r i) k*B k (c j)
  exact Equiv.sum_comp m _

/-- Reindex the true augmented certificate by actual bijections. Fixed
    mark labels can be made the literal last label using a permutation;
    the pair correction labels are likewise honest bijections. -/
theorem augmented_reindex_actual (n:N'≃N) (u:U'≃U) (p:P'≃P) (d:D'≃D) (h:H'≃H)
    (A:Matrix N U K) (B:Matrix P D K) (C:H→Matrix N D K)
    (onto:∀ R:Matrix N D K, ∃ X:Matrix U D K,∃Y:Matrix N P K,∃l:H→K,
      A*X+Y*B+(∑ i,l i•C i)=R) :
    ∀ R:Matrix N' D' K,∃ X:Matrix U' D' K,∃Y:Matrix N' P' K,∃l:H'→K,
      A.submatrix n u*X+Y*B.submatrix p d+(∑ i,l i•(C (h i)).submatrix n d)=R := by
  classical
  intro R
  let R0:=R.submatrix n.symm d.symm
  obtain ⟨X,Y,l,eq⟩:=onto R0
  refine ⟨X.submatrix u d,Y.submatrix n p,(fun i=>l (h i)),?_⟩
  rw [product_reindex_actual,product_reindex_actual]
  have hs:(∑ i:H',l (h i)•(C (h i)).submatrix n d)=(∑ i:H,l i•C i).submatrix n d := by
    ext a b
    simp only [Finset.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply]
    exact Equiv.sum_comp h _
  rw [hs]
  have e:=congrArg (fun M:Matrix N D K=>M.submatrix n d) eq
  simpa [R0,Matrix.add_apply,Matrix.submatrix_apply] using e

omit [Fintype N] [Fintype U] [Fintype P] [Fintype D] [Fintype H]
  [Fintype N'] [Fintype U'] [Fintype P'] [Fintype D'] [Fintype H'] in
/-- A prescribed real marked radial is made the required literal label
    by swapping two indices, rather than altering its physical position. -/
theorem equiv_prescribed_label (e:N'≃N) (i:N') (v:N) [DecidableEq N'] :
    ∃ e':N'≃N,e' i=v := by
  refine ⟨(Equiv.swap i (e.symm v)).trans e,?_⟩
  simp

#print axioms product_reindex_actual
#print axioms augmented_reindex_actual
#print axioms equiv_prescribed_label
end RectangularH3.FBOriginalV24
