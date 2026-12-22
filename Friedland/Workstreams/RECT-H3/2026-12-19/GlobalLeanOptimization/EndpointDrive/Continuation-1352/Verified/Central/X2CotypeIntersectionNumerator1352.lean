import X2PhysicalKernelPivot0203
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.X2
open Matrix MvPolynomial
open scoped Matrix

variable {N I J : Type*} [Fintype N] [DecidableEq N]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Target columns in the intersection are read from the two actual
owner banks. The cofactor uses the labelled pair, not a fresh plane. -/
def cotypeIntersectionNumerator1352 {R : Type*} [CommRing R]
    (A : Matrix N I R) (B : Matrix N J R) (p : N ↪ I ⊕ J) :
    Matrix N (I ⊕ J) R :=
  fromCols A 0 * physicalKernelNumerator0203 (fromCols A (-B)) p

variable {K : Type*} [Field K]

omit [Fintype N] [DecidableEq N] [DecidableEq I] [DecidableEq J] in
private theorem cotype_intersection_of_kernel1352
    (A : Matrix N I K) (B : Matrix N J K) (v : I ⊕ J → K)
    (hv : (fromCols A (-B)).mulVec v = 0) :
    (fromCols A (0 : Matrix N J K)).mulVec v ∈
      LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin := by
  rw [fromCols_mulVec,zero_mulVec,add_zero]
  refine ⟨⟨_,rfl⟩,⟨v ∘ Sum.inr,?_⟩⟩
  rw [fromCols_mulVec,neg_mulVec,← sub_eq_add_neg] at hv
  exact (sub_eq_zero.mp hv).symm

theorem cotype_intersection_numerator_le1352
    (A : Matrix N I K) (B : Matrix N J K) (p : N ↪ I ⊕ J) :
    LinearMap.range (cotypeIntersectionNumerator1352 A B p).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin := by
  rintro x ⟨u,rfl⟩
  change (fromCols A (0 : Matrix N J K) *
    physicalKernelNumerator0203 (fromCols A (-B)) p).mulVec u ∈ _
  rw [← Matrix.mulVec_mulVec]
  apply cotype_intersection_of_kernel1352
  rw [Matrix.mulVec_mulVec,physical_kernel_columns_vanish0203,zero_mulVec]

theorem cotype_intersection_numerator_exact1352
    (A : Matrix N I K) (B : Matrix N J K) (p : N ↪ I ⊕ J)
    (hp : ((fromCols A (-B)).submatrix id p).det ≠ 0) :
    LinearMap.range (cotypeIntersectionNumerator1352 A B p).mulVecLin =
      LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin := by
  apply le_antisymm (cotype_intersection_numerator_le1352 A B p)
  intro x hx
  obtain ⟨a,ha⟩ := hx.1
  obtain ⟨b,hb⟩ := hx.2
  let v := Sum.elim a b
  have hv : v ∈ LinearMap.ker (fromCols A (-B)).mulVecLin := by
    change (fromCols A (-B)).mulVec (Sum.elim a b) = 0
    rw [fromCols_mulVec_sumElim,neg_mulVec,← sub_eq_add_neg]
    exact sub_eq_zero.mpr (ha.trans hb.symm)
  rw [← physical_kernel_numerator_range0203 _ p hp] at hv
  obtain ⟨u,hu⟩ := hv
  refine ⟨u,?_⟩
  change (fromCols A (0 : Matrix N J K) *
    physicalKernelNumerator0203 (fromCols A (-B)) p).mulVec u = x
  rw [← Matrix.mulVec_mulVec]
  change (physicalKernelNumerator0203 (fromCols A (-B)) p).mulVec u = Sum.elim a b at hu
  rw [hu,fromCols_mulVec_sumElim,zero_mulVec,add_zero]
  exact ha

/-- Assemble all charts in one polynomial target bank. Distinct local
specializations can use different pivot columns without changing this
bank or its variable ring. -/
def cotypeUniversalIntersection1352 {R : Type*} [CommRing R]
    (A : Matrix N I R) (B : Matrix N J R) :
    Matrix N ((N ↪ I ⊕ J) × (I ⊕ J)) R :=
  Matrix.of fun i q => cotypeIntersectionNumerator1352 A B q.1 i q.2

theorem cotype_universal_intersection_exact1352
    (A : Matrix N I K) (B : Matrix N J K) (p : N ↪ I ⊕ J)
    (hp : ((fromCols A (-B)).submatrix id p).det ≠ 0) :
    LinearMap.range (cotypeUniversalIntersection1352 A B).mulVecLin =
      LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin := by
  classical
  rw [Matrix.range_mulVecLin]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    apply cotype_intersection_numerator_le1352 A B q.1
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨q.2,rfl⟩
  · rw [← cotype_intersection_numerator_exact1352 A B p hp,Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨(p,j),rfl⟩

private theorem cotype_fromCols_map1352 {R S I J N : Type*}
    (f : R → S) (A : Matrix N I R) (B : Matrix N J R) :
    (fromCols A B).map f = fromCols (A.map f) (B.map f) := by
  ext i j
  cases j <;> rfl

theorem cotype_universal_intersection_eval1352 {σ : Type*}
    (A : Matrix N I (MvPolynomial σ K)) (B : Matrix N J (MvPolynomial σ K)) (x : σ → K) :
    (cotypeUniversalIntersection1352 A B).map (eval x) =
      cotypeUniversalIntersection1352 (A.map (eval x)) (B.map (eval x)) := by
  ext i q
  change eval x ((cotypeIntersectionNumerator1352 A B q.1) i q.2) =
    cotypeIntersectionNumerator1352 (A.map (eval x)) (B.map (eval x)) q.1 i q.2
  suffices (cotypeIntersectionNumerator1352 A B q.1).map (eval x) =
      cotypeIntersectionNumerator1352 (A.map (eval x)) (B.map (eval x)) q.1 by
    exact congrArg (fun M : Matrix N (I ⊕ J) K => M i q.2) this
  unfold cotypeIntersectionNumerator1352
  rw [Matrix.map_mul,physical_kernel_numerator_eval0203,cotype_fromCols_map1352,
    cotype_fromCols_map1352,Matrix.map_zero _ (map_zero (eval x)),Matrix.map_neg _ (map_neg (eval x))]

#print axioms cotype_intersection_numerator_le1352
#print axioms cotype_intersection_numerator_exact1352
#print axioms cotype_universal_intersection_exact1352
#print axioms cotype_universal_intersection_eval1352
end RectangularH3.X2
