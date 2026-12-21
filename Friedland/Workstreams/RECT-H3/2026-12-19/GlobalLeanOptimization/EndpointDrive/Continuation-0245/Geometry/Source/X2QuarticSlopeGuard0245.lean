import X2QuarticScaledRow0245
import Mathlib.Algebra.Polynomial.Roots

namespace RectangularH3.X2
open Polynomial
open scoped BigOperators

theorem chain_slope_tag_coeff_0245 (τ lam t : ℂ) :
    (chainSlope0245 τ lam t).coeff 2 = t := by
  simp [chainSlope0245,chainSlopeDelta0245,Polynomial.coeff_X_mul,Polynomial.coeff_C_mul]

/-- Restore a nonzero original parameter on the same polynomial family.
The rank minor may be chosen at the special fibre, but its nonzero value
and all actual distinct-slope guards hold together at this ε. -/
theorem chain_nonspecialized_guard_0245 {H : Type*} [Fintype H]
    (τ lam t : H → ℂ) (ht : Function.Injective t) (minor : ℂ[X])
    (hminor : minor.eval 0 ≠ 0) :
    ∃ ε : ℂ, ε ≠ 0 ∧
      Function.Injective (fun j => (chainSlope0245 (τ j) (lam j) (t j)).eval ε) ∧
      minor.eval ε ≠ 0 := by
  classical
  let s (j : H) := chainSlope0245 (τ j) (lam j) (t j)
  let diff (q : H × H) : ℂ[X] := if q.1=q.2 then 1 else s q.1-s q.2
  have hd (q : H × H) : diff q ≠ 0 := by
    by_cases he : q.1=q.2
    · simp [diff,he]
    · intro hz
      have hpol : s q.1 = s q.2 := sub_eq_zero.mp (by simpa [diff,he] using hz)
      have hh := congrArg (fun p : ℂ[X] => p.coeff 2) hpol
      have htag : t q.1=t q.2 := by simpa only [s,chain_slope_tag_coeff_0245] using hh
      exact he (ht htag)
  have hm : minor ≠ 0 := by intro h; simp [h] at hminor
  let P := X * minor * (∏ q : H × H, diff q)
  have hp : P ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero hm)
    (Finset.prod_ne_zero_iff.mpr fun q _ => hd q)
  obtain ⟨ε,hε⟩ : ∃ ε : ℂ, P.eval ε ≠ 0 := by
    by_contra! h
    exact hp (Polynomial.funext fun x => by simpa using h x)
  have hval : ε * minor.eval ε * (∏ q : H × H, (diff q).eval ε) ≠ 0 := by
    simpa [P,Polynomial.eval_prod] using hε
  have hprefix : ε * minor.eval ε ≠ 0 := left_ne_zero_of_mul hval
  have hproduct : (∏ q : H × H, (diff q).eval ε) ≠ 0 := right_ne_zero_of_mul hval
  refine ⟨ε,left_ne_zero_of_mul hprefix,?_,right_ne_zero_of_mul hprefix⟩
  intro i j hij
  by_contra hj
  have hne := (Finset.prod_ne_zero_iff.mp hproduct) (i,j) (Finset.mem_univ _)
  apply hne
  simp [diff,hj,s,hij]

#print axioms chain_slope_tag_coeff_0245
#print axioms chain_nonspecialized_guard_0245
end RectangularH3.X2
