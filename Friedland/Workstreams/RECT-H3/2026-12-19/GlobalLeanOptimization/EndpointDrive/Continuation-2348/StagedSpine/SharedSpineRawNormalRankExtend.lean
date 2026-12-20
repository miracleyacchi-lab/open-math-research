import SharedSpinePolynomialRankExtend
import SharedSpineOriginalNormalFamily

namespace RectangularH3.SharedSpine
open Matrix Polynomial Module LinearMap
variable {K C V : Type*} [Field K]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Matrix rank continuation applies to the same polynomial linear maps,
using arbitrary constant bases only inside the rank proof. -/
theorem polynomial_linear_rank_bound_of_infinite
    (F : K → C →ₗ[K] V)
    (hpol : ∀ (u : C) (v : Dual K V), ∃ q : K[X], ∀ t, q.eval t = v (F t u))
    (p : ℕ) (S : Set K) (hS : S.Infinite)
    (hR : ∀ t ∈ S, finrank K (LinearMap.range (F t)) ≤ p) :
    ∀ t, finrank K (LinearMap.range (F t)) ≤ p := by
  classical
  let bC := Module.finBasis K C
  let bV := Module.finBasis K V
  choose q hq using hpol
  let N : Matrix (Fin (finrank K V)) (Fin (finrank K C)) K[X] :=
    fun i j => q (bC j) (bV.coord i)
  have hN (t : K) : N.map (Polynomial.evalRingHom t) = (F t).toMatrix bC bV := by
    ext i j
    change (q (bC j) (bV.coord i)).eval t = _
    rw [LinearMap.toMatrix_apply]
    exact hq _ _ _
  have hEq (t : K) : (N.map (Polynomial.evalRingHom t)).rank = finrank K (LinearMap.range (F t)) := by
    rw [hN,Matrix.rank_eq_finrank_range_toLin _ bV bC,Matrix.toLin_toMatrix]
  have h := polynomial_matrix_rank_bound_of_infinite N p S hS (fun t ht => (hEq t).trans_le (hR t ht))
  intro t
  exact (hEq t) ▸ h t

namespace Literal
theorem raw_normal_rank_bound_of_infinite {a b c : ℕ}
    (N : RawIndex a b c → ℂ[X]) (p : ℕ) (S : Set ℂ) (hS : S.Infinite)
    (h : ∀ t ∈ S, finrank ℂ (LinearMap.range (rawNormal fun i => (N i).eval t)) ≤ p) :
    ∀ t, finrank ℂ (LinearMap.range (rawNormal fun i => (N i).eval t)) ≤ p := by
  apply polynomial_linear_rank_bound_of_infinite _ _ p S hS h
  intro u v
  obtain ⟨q,hq,_⟩ := rawNormal_polynomial_probe N u v
  exact ⟨q,hq⟩

#print axioms raw_normal_rank_bound_of_infinite
end Literal
end RectangularH3.SharedSpine
