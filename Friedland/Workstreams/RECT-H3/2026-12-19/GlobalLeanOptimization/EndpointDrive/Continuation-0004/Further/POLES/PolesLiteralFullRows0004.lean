import PolesLiteralDerivatives

namespace RectangularH3.FiveCorePoles
open Matrix
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [Infinite K]

/-- The simultaneous POLES hit configuration kills the conormal with all
four source rows. The six plus seventh contracts are literal source-row
derivatives, not the already-reduced Eq.(3). The tangent equation is read
on the actual seventh column and the shared, unchanged target extra. -/
theorem poles_full_literal_rows_zero {n m : ℕ}
    (hm : m≤n+1) (hextra : m=n+1 → 2≤n) :
    ∃ (b : Fin 6 → K) (d : Fin n → Fin 3 → Fin 2 → K),
    let ell := fun u : Fin n => polesFirstSixLift2329 (polesStart2329 n m u.val)
    let last := fun v : Fin m => polesTargetLast2329 n m v.val
    let z := fun v : Fin m => polesFirstSix.mulVec b + last v
    (∀ u t i, d u t i ≠ 0) ∧
    ∀ (beta : Fin n → Fin m → Fin 3 → (Fin 3 → K) →ₗ[K] K)
        (beta₀ : Fin n → Fin m → (Fin 3 → K) →ₗ[K] K)
        (extra : Fin m → (Fin 3 → K) →ₗ[K] K),
      (∀ u v, poles_row_seventh (extra v) (beta₀ u v) (beta u v) = 0) →
      (∀ u v t i, poles_row_first_six (ell u) b (d u) (beta₀ u v)
        (extra v) (beta u v) t i = 0) →
      (∀ u v t, beta u v t
        ((polesFirstSix.mulVec (ell u) + last v) +
          (d u t 0 • polesPlaneFrame t 0 + d u t 1 • polesPlaneFrame t 1))=0) →
      (∀ v, extra v (z v)=0) →
      (∀ u t, ∑ v : Fin m, beta u v t (z v)=0) →
      (∀ v, extra v=0) ∧ (∀ u v t, beta u v t=0) ∧ (∀ u v, beta₀ u v=0) := by
  obtain ⟨b,d,hd,hK⟩ := poles_conormal_zero_at_literal_hit_placement2329 (K := K) hm hextra
  refine ⟨b,d,hd,?_⟩
  intro beta beta₀ extra h7 h6 hSing hExtra hRes
  obtain ⟨he,hb⟩ := hK beta extra
    (fun u v t i => poles_row_first_six_reduction _ _ _ _ _ _
      (h7 u v) t i (h6 u v t i))
    (fun u v t => by
      have hS := hSing u v t
      rw [poles_original_h_readback2329] at hS
      exact hS)
    hExtra hRes
  exact ⟨he,hb,fun u v => poles_beta_zero_readback _ _ _ (h7 u v) (hb u v) (he v)⟩

#print axioms poles_full_literal_rows_zero
end RectangularH3.FiveCorePoles
