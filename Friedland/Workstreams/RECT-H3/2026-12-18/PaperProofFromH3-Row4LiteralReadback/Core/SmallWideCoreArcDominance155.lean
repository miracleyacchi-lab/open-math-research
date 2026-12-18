import SmallWideCoreGraphChart154
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext

namespace RectangularH3.FortyEight.SmallWide
open Filter MvPolynomial
open scoped Topology BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem arc_detect_lowest155 (p : MvPolynomial ι ℂ) (m : ℕ)
    (hd : ∀ d ∈ p.support, m ≤ Finsupp.degree d)
    (x : ℂ → ι → ℂ) (v : ι → ℂ)
    (hx : x 0 = 0)
    (hDeriv : ∀ i, HasDerivAt (fun t => x t i) (v i) 0)
    (hV : eval v (homogeneousComponent m p) ≠ 0) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, eval (x t) p ≠ 0 := by
  classical
  let slope (t : ℂ) (i : ι) := t⁻¹ * x t i
  have hs (i : ι) : Tendsto (fun t => slope t i) (𝓝[≠] 0) (𝓝 (v i)) := by
    have hz : x 0 i = 0 := congrFun hx i
    simpa [slope,hz,smul_eq_mul] using (hDeriv i).tendsto_slope_zero
  let S (t : ℂ) := ∑ d ∈ p.support, t ^ (d.degree-m) *
    (p.coeff d * ∏ i, slope t i ^ d i)
  have ht : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hLimit : Tendsto S (𝓝[≠] 0) (𝓝 (eval v (homogeneousComponent m p))) := by
    have hT : Tendsto S (𝓝[≠] 0) (𝓝 (∑ d ∈ p.support, (0 : ℂ) ^ (d.degree-m) *
        (p.coeff d * ∏ i, v i ^ d i))) :=
      tendsto_finsetSum p.support fun d _ =>
        (ht.pow _).mul (tendsto_const_nhds.mul
          (tendsto_finsetProd Finset.univ fun i _ => (hs i).pow _))
    have he : (∑ d ∈ p.support, (0 : ℂ) ^ (d.degree-m) *
        (p.coeff d * ∏ i, v i ^ d i)) = eval v (homogeneousComponent m p) := by
      rw [homogeneousComponent_apply, map_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hdp
      have hEval : eval v (monomial d (p.coeff d)) = p.coeff d * ∏ i, v i ^ d i := by
        rw [eval_monomial, Finsupp.prod_pow]
      rw [hEval]
      by_cases h : d.degree = m
      · simp [h]
      · have hh : d.degree - m ≠ 0 := by have hm := hd d hdp; omega
        simp [h,zero_pow hh]
    rwa [← he]
  have hForm (t : ℂ) (ht0 : t ≠ 0) : eval (x t) p = t^m * S t := by
    rw [eval_eq', show S t = _ from rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hdp
    have hx' (i : ι) : x t i = t * slope t i := by simp [slope,← mul_assoc, mul_inv_cancel₀ ht0]
    simp_rw [hx', mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
    rw [← mul_assoc (t^m), ← pow_add, Nat.add_sub_of_le (hd d hdp)]
    ring
  have htn : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hLimit.eventually_ne hV,htn] with t hS ht0
  rw [hForm t ht0]
  exact mul_ne_zero (pow_ne_zero _ ht0) hS

/-- Zariski density at the zero graph: no nonzero polynomial vanishes
on an image admitting all analytic one-variable directions at the seed.
The arc may depend on the target direction, not on a polynomial's value. -/
theorem core_arc_dominance155 (S : Set (ι → ℂ))
    (hArc : ∀ v : ι → ℂ, ∃ x : ℂ → ι → ℂ, x 0 = 0 ∧
      (∀ i, HasDerivAt (fun t => x t i) (v i) 0) ∧
      (∀ᶠ t : ℂ in 𝓝[≠] 0, x t ∈ S))
    (p : MvPolynomial ι ℂ) (hp : p ≠ 0) :
    ∃ z ∈ S, eval z p ≠ 0 := by
  classical
  have hn : p.support.Nonempty := by
    by_contra! h
    apply hp
    apply MvPolynomial.ext
    intro d
    by_contra hd
    have nz : coeff d p ≠ 0 := by simpa using hd
    have hm := mem_support_iff.mpr nz
    rw [h] at hm
    exact Finset.notMem_empty d hm
  obtain ⟨d,hd,hmin⟩ := Finset.exists_min_image p.support Finsupp.degree hn
  let m := d.degree
  have hH : homogeneousComponent m p ≠ 0 := by
    intro he
    have hh := congrArg (coeff d) he
    rw [coeff_homogeneousComponent, if_pos rfl, coeff_zero] at hh
    exact (mem_support_iff.mp hd) hh
  obtain ⟨v,hv⟩ : ∃ v : ι → ℂ, eval v (homogeneousComponent m p) ≠ 0 := by
    by_contra! hh
    apply hH
    apply MvPolynomial.funext
    intro v
    simpa using hh v
  obtain ⟨x,hx,hD,hS⟩ := hArc v
  have ht := (hS.and (arc_detect_lowest155 p m hmin x v hx hD hv)).exists
  obtain ⟨t,htS,htN⟩ := ht
  exact ⟨x t,htS,htN⟩

#print axioms arc_detect_lowest155
#print axioms core_arc_dominance155
end
end RectangularH3.FortyEight.SmallWide
