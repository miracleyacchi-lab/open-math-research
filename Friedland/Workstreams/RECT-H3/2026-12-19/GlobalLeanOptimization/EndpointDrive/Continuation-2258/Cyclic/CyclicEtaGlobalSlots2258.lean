import CyclicEtaCleared2258

namespace RectangularH3.G29OneTarget
open MvPolynomial
open scoped BigOperators

variable {σ I J G : Type*} [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq G]

noncomputable def etaWholeRosterGuard2258 (A : I → J → G) (center : I → G → ℂ)
    (speed : I → J → ℂ) (η : σ) : MvPolynomial σ ℂ :=
  X η * ∏ i : I, ∏ u : J, etaProduct2258 (A i) (center i) (speed i) η u

omit [DecidableEq J] in
theorem eta_whole_roster_guard_ne2258 (A : I → J → G) (center : I → G → ℂ)
    (speed : I → J → ℂ) (η : σ) (hc : ∀ i, Function.Injective (center i)) :
    etaWholeRosterGuard2258 A center speed η ≠ 0 := by
  apply mul_ne_zero (MvPolynomial.X_ne_zero η)
  refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun u _ hz => ?_))
  have h := eta_product_at_zero_ne2258 (A i) (center i) (speed i) η (fun _ => 0) u rfl (hc i)
  rw [hz, map_zero] at h
  exact h rfl

omit [DecidableEq J] in
theorem eta_valid_slopes_of_roster_guard2258 (A : I → J → G) (center : I → G → ℂ)
    (speed : I → J → ℂ) (η : σ) (t : σ → ℂ)
    (hs : ∀ i, Function.Injective (speed i))
    (hg : eval t (etaWholeRosterGuard2258 A center speed η) ≠ 0) :
    t η ≠ 0 ∧
      (∀ i u, eval t (etaProduct2258 (A i) (center i) (speed i) η u) ≠ 0) ∧
      ∀ i, Function.Injective (slope2258 (A i) (center i) (speed i) (t η)) := by
  simp only [etaWholeRosterGuard2258, map_mul, eval_X, map_prod] at hg
  have hη := left_ne_zero_of_mul hg
  have hD (i : I) (u : J) : eval t (etaProduct2258 (A i) (center i) (speed i) η u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hg) i (Finset.mem_univ i))
       u (Finset.mem_univ u)
  refine ⟨hη,hD,fun i j u h => ?_⟩
  by_cases hA : A i j = A i u
  · have hd : (t η) * (speed i j - speed i u) = 0 := by
      rw [mul_sub]
      have he : center i (A i u) + t η * speed i j = center i (A i u) + t η * speed i u := by
        simpa only [slope2258, hA] using h
      exact sub_eq_zero.mpr (add_left_cancel he)
    exact hs i (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hη))
  · have hn : eval t (etaDen2258 (A i) (center i) (speed i) η u j) ≠ 0 := by
      have h' := hD i u
      rw [etaProduct2258, map_prod] at h'
      exact Finset.prod_ne_zero_iff.mp h' j (Finset.mem_univ j)
    rw [eta_eval_denom2258 (A i) (center i) (speed i) η t u j hA, h, sub_self] at hn
    exact False.elim (hn rfl)

#print axioms eta_whole_roster_guard_ne2258
#print axioms eta_valid_slopes_of_roster_guard2258

end RectangularH3.G29OneTarget
