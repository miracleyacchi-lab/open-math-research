import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Coprime.Lemmas

namespace RectangularH3.X2
open Polynomial Matrix
open scoped BigOperators

/-- Recover the polynomial vector for the very same matrix and evaluation knots,
as used in V24 §8.26. No repeated-root division or independent witness matrix. -/
theorem long_literal_cofactor1237 {k I H : Type*} [Field k]
    [Fintype I] [DecidableEq I] [Fintype H]
    (J : Matrix I I k[X]) (F : I → k[X]) (t : H → k)
    (ht : Function.Injective t) (hdet : J.det ≠ 0)
    (hfac : J.det ∣ (Finset.univ.prod (fun h : H => Polynomial.X - Polynomial.C (t h))))
    (hEval : ∀ h i, eval (t h) (J.adjugate.mulVec F i) = 0) :
    ∃ G : I → k[X], J.mulVec G = F := by
  classical
  have d (i : I) : J.det ∣ J.adjugate.mulVec F i := hfac.trans
    (Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C ht)
      (fun h => Polynomial.dvd_iff_isRoot.mpr (hEval h i)))
  choose G hG using d
  have he : J.adjugate.mulVec F = J.det • G := funext hG
  have hc : J.det • F = J.det • J.mulVec G := by
    calc
      J.det • F = (J * J.adjugate).mulVec F := by
        rw [Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
      _ = J.mulVec (J.adjugate.mulVec F) := by rw [Matrix.mulVec_mulVec]
      _ = J.det • J.mulVec G := by rw [he,Matrix.mulVec_smul]
  refine ⟨G,funext fun i => ?_⟩
  exact (mul_left_cancel₀ hdet (congrFun hc i)).symm

#print axioms long_literal_cofactor1237
end RectangularH3.X2
