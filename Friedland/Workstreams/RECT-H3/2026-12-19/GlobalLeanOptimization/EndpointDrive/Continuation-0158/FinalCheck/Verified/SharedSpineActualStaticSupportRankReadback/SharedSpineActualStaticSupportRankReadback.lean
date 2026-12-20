import SharedSpineActualSupportCurvesFromMax
import Mathlib.LinearAlgebra.Dual.Basis

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- The same literal support restriction used in the moving physical
pivot is the matrix of the stationary local quotient restriction.
This identifies its rank w with the one used by the outside onto proof. -/
theorem actual_static_support_restriction_rank_eq {I : Type} [Fintype I] {a b c : ℕ}
    (N : RawIndex a b c → ℂ) (x : Fin a → ℂ) (y : Fin b → ℂ)
    (U : Submodule ℂ (Vel a b)) (bU : Basis I ℂ U) :
    (actual_static_support_restriction N x y (fun j => (bU j).val)).rank =
    finrank ℂ (LinearMap.range (((pairDLinear x y).comp U.subtype).dualMap.comp (rawNormal N))) := by
  classical
  let T := ((pairDLinear x y).comp U.subtype).dualMap.comp (rawNormal N)
  let e := Pi.basisFun ℂ (Fin c)
  have hm : actual_static_support_restriction N x y (fun j => (bU j).val) =
      T.toMatrix e bU.dualBasis := by
    ext i k
    rw [LinearMap.toMatrix_apply]
    change (∑ p : Fin a, ∑ q : Fin b, N (p,q,k) *
      pairD x (bU i).val.1 y (bU i).val.2 p q) =
      bU.dualBasis.repr (T (e k)) i
    rw [Module.Basis.dualBasis_repr]
    have he : e k = Pi.single k (1 : ℂ) := Pi.basisFun_apply ℂ (Fin c) k
    rw [he]
    change _ = rawNormal N (Pi.single k 1) (pairD x (bU i).val.1 y (bU i).val.2)
    rw [rawNormal_apply,Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hkk
      simp [Pi.single_eq_of_ne hkk]
    · simp
  rw [hm,Matrix.rank_eq_finrank_range_toLin _ bU.dualBasis e,Matrix.toLin_toMatrix]

#print axioms actual_static_support_restriction_rank_eq
end RectangularH3.SharedSpine.Literal
