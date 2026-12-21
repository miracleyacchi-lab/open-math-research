import ContactOpen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RectangularH3.G29OneTarget
open MvPolynomial
open scoped BigOperators

variable {σ J G : Type*} [Fintype J] [DecidableEq J] [DecidableEq G]

noncomputable def slope2258 (A : J → G) (center : G → ℂ) (speed : J → ℂ)
    (η : ℂ) (j : J) : ℂ := center (A j) + η * speed j

noncomputable def etaDen2258 (A : J → G) (center : G → ℂ)
    (speed : J → ℂ) (η : σ) (u j : J) : MvPolynomial σ ℂ :=
  if A j = A u then 1 else C (center (A j) - center (A u)) + X η * C (speed j - speed u)

noncomputable def etaProduct2258 (A : J → G) (center : G → ℂ)
    (speed : J → ℂ) (η : σ) (u : J) : MvPolynomial σ ℂ :=
  ∏ j : J, etaDen2258 A center speed η u j

noncomputable def etaNumerator2258 (A : J → G) (center : G → ℂ)
    (speed : J → ℂ) (V : G → ℂ) (η : σ) (u j : J) : MvPolynomial σ ℂ :=
  if j = u then 0
  else if A j = A u then etaProduct2258 A center speed η u * C (V (A j))
  else (∏ k ∈ (Finset.univ.erase j), etaDen2258 A center speed η u k) *
    (X η * C (speed j * V (A j) - speed u * V (A u)))

omit [Fintype J] [DecidableEq J] in
theorem eta_eval_denom2258 (A : J → G) (center : G → ℂ) (speed : J → ℂ)
    (η : σ) (t : σ → ℂ) (u j : J) (hg : A j ≠ A u) :
    eval t (etaDen2258 A center speed η u j) =
      slope2258 A center speed (t η) j - slope2258 A center speed (t η) u := by
  simp only [etaDen2258, if_neg hg, map_add, map_mul, eval_C, eval_X, slope2258]
  ring

omit [DecidableEq J] in
theorem eta_product_at_zero_ne2258 (A : J → G) (center : G → ℂ) (speed : J → ℂ)
    (η : σ) (t : σ → ℂ) (u : J) (ht : t η = 0) (hc : Function.Injective center) :
    eval t (etaProduct2258 A center speed η u) ≠ 0 := by
  rw [etaProduct2258, map_prod]
  refine Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)
  by_cases hg : A j = A u
  · simp [etaDen2258, hg]
  · rw [eta_eval_denom2258 A center speed η t u j hg]
    simpa [slope2258, ht] using (sub_ne_zero.mpr (fun he => hg (hc he)) :
      center (A j) - center (A u) ≠ 0)

theorem eta_numerator_at_zero2258 (A : J → G) (center : G → ℂ) (speed : J → ℂ)
    (V : G → ℂ) (η : σ) (t : σ → ℂ) (u j : J) (ht : t η = 0) :
    eval t (etaNumerator2258 A center speed V η u j) =
      eval t (etaProduct2258 A center speed η u) *
        (if j = u then 0 else if A j = A u then V (A j) else 0) := by
  by_cases hj : j = u
  · simp [etaNumerator2258, hj]
  by_cases hg : A j = A u
  · simp [etaNumerator2258, hj, hg]
  · simp [etaNumerator2258, hj, hg, ht]

/-- Each cleared entry agrees with the genuine finite-η secant. The same
common factor clears a whole packet, preserving its kernel relation. -/
theorem eta_numerator_readback2258 (A : J → G) (center : G → ℂ) (speed : J → ℂ)
    (V : G → ℂ) (η : σ) (t : σ → ℂ) (u j : J)
    (hη : t η ≠ 0) (hu : Function.Injective speed)
    (hD : eval t (etaProduct2258 A center speed η u) ≠ 0) :
    eval t (etaNumerator2258 A center speed V η u j) =
      eval t (etaProduct2258 A center speed η u) *
       (((t η * speed j) * V (A j) - (t η * speed u) * V (A u)) /
        (slope2258 A center speed (t η) j - slope2258 A center speed (t η) u)) := by
  by_cases hj : j = u
  · subst j
    simp [etaNumerator2258]
  by_cases hg : A j = A u
  · have hs : speed j - speed u ≠ 0 := sub_ne_zero.mpr fun he => hj (hu he)
    have hd : slope2258 A center speed (t η) j - slope2258 A center speed (t η) u =
        t η * (speed j - speed u) := by simp [slope2258, hg]; ring
    have he : ((t η * speed j) * V (A j) - (t η * speed u) * V (A u)) =
        (t η * (speed j - speed u)) * V (A j) := by rw [hg]; ring
    rw [hd, he, mul_comm (t η * (speed j - speed u)),
      mul_div_cancel_right₀ _ (mul_ne_zero hη hs)]
    simp [etaNumerator2258, hj, hg]
  · let q := etaDen2258 A center speed η u
    have hprod := Finset.prod_erase_mul (Finset.univ : Finset J) q (Finset.mem_univ j)
    change (∏ k ∈ Finset.univ.erase j, q k) * q j = etaProduct2258 A center speed η u at hprod
    have heval := congrArg (eval t : MvPolynomial σ ℂ →+* ℂ) hprod
    rw [map_mul, show eval t (q j) = _ from eta_eval_denom2258 A center speed η t u j hg] at heval
    have hn : slope2258 A center speed (t η) j - slope2258 A center speed (t η) u ≠ 0 :=
      right_ne_zero_of_mul (fun he => hD (heval.symm.trans he))
    rw [← heval]
    simp only [etaNumerator2258, if_neg hj, if_neg hg, map_mul, eval_X, eval_C]
    change eval t (∏ k ∈ Finset.univ.erase j, q k) * _ = _
    field_simp

#print axioms eta_product_at_zero_ne2258
#print axioms eta_numerator_at_zero2258
#print axioms eta_numerator_readback2258

end RectangularH3.G29OneTarget
