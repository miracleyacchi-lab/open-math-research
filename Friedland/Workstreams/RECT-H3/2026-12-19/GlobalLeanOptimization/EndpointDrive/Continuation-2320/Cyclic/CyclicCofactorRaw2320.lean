import CyclicKernelNumerator2258
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace RectangularH3.G29OneTarget
open Matrix

variable {E I J : Type*} [Fintype E] [Fintype I] [Fintype J] [DecidableEq E] [DecidableEq I]
open scoped BigOperators

section Ring
variable {R : Type*} [CommRing R]

/-- [Y_next | the chosen part of Y_i]. The row index is the native
second coordinate, merely reindexed as E⊕I. -/
def pivotBank2320 (Yn : Matrix (E ⊕ I) E R) (Yi : Matrix (E ⊕ I) I R) :
    Matrix (E ⊕ I) (E ⊕ I) R := Matrix.fromCols Yn Yi

def cofactorPivot2320 (A : Matrix (E ⊕ I) (E ⊕ I) R) (B : Matrix (E ⊕ I) J R)
    (v : J → R) : (E ⊕ I) → R := -(A.adjugate.mulVec (B.mulVec v))

/-- Coefficients on the original donor only. The auxiliary predecessor or
successor coefficients are not additional physical marks. -/
def cofactorOwn2320 (A : Matrix (E ⊕ I) (E ⊕ I) R) (B : Matrix (E ⊕ I) J R)
    (v : J → R) : (I ⊕ J) → R := Sum.elim (cofactorPivot2320 A B v ∘ Sum.inr) (A.det • v)

/-- Ring-valued native relation. In particular it holds for raw
polynomials before any evaluation or division in the quotient. -/
theorem cofactor_native_relation2320
    (Yn : Matrix (E ⊕ I) E R) (Yi : Matrix (E ⊕ I) I R) (B : Matrix (E ⊕ I) J R) (w : J → R) :
    Yn.mulVec (cofactorPivot2320 (pivotBank2320 Yn Yi) B w ∘ Sum.inl) +
      (Matrix.fromCols Yi B).mulVec (cofactorOwn2320 (pivotBank2320 Yn Yi) B w) = 0 := by
  let A := pivotBank2320 Yn Yi
  have h : A.mulVec (cofactorPivot2320 A B w) + B.mulVec (A.det • w) = 0 := by
    rw [cofactorPivot2320, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, neg_add_cancel]
  change Yn.mulVec (cofactorPivot2320 A B w ∘ Sum.inl) +
      (Matrix.fromCols Yi B).mulVec (cofactorOwn2320 A B w) = 0
  rw [cofactorOwn2320, Matrix.fromCols_mulVec_sumElim, ← add_assoc]
  rwa [show A = Matrix.fromCols Yn Yi from rfl, Matrix.fromCols_mulVec] at h

end Ring

/-- Completeness on the *actual* quotient kernel: existence of the
successor coefficients is precisely Y_i w ∈ im Y_next. -/
theorem cofactor_own_complete2320
    (Yn : Matrix (E ⊕ I) E ℂ) (Yi : Matrix (E ⊕ I) I ℂ)
    (B : Matrix (E ⊕ I) J ℂ)
    (hdet : (pivotBank2320 Yn Yi).det ≠ 0)
    (u : (I ⊕ J) → ℂ)
    (hrel : ∃ v : E → ℂ, Yn.mulVec v + (Matrix.fromCols Yi B).mulVec u = 0) :
    ∃ w : J → ℂ, u = cofactorOwn2320 (pivotBank2320 Yn Yi) B w := by
  obtain ⟨v,hv⟩ := hrel
  let s : (E ⊕ I) → ℂ := Sum.elim v (u ∘ Sum.inl)
  have hh : (pivotBank2320 Yn Yi).mulVec s + B.mulVec (u ∘ Sum.inr) = 0 := by
    rw [pivotBank2320, Matrix.fromCols_mulVec_sumElim, add_assoc]
    rwa [Matrix.fromCols_mulVec] at hv
  obtain ⟨w,hs,ht⟩ :=
    cleared_donor_kernel_complete2258 (pivotBank2320 Yn Yi) B hdet s (u ∘ Sum.inr) hh
  refine ⟨w,?_⟩
  funext j
  rcases j with j|j
  · exact congrFun hs (.inr j)
  · exact congrFun ht j

#print axioms cofactor_native_relation2320
#print axioms cofactor_own_complete2320
end RectangularH3.G29OneTarget
