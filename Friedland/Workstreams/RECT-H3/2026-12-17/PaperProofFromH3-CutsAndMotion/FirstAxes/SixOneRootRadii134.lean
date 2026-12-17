import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

/-! G49A §1.2: explicit positive, distinct root radii force the weighted
cycle factors to have simple, mutually disjoint, nonzero roots. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators
open Polynomial
noncomputable section

def radiusFactor (r : ℝ) (m : ℕ) : Polynomial ℂ := X^m-C ((r:ℂ)^m)

theorem radiusFactor_norm {r : ℝ} (hr : 0<r) {m : ℕ} (hm : 0<m) {x : ℂ}
    (h : (radiusFactor r m).eval x=0) : ‖x‖=r := by
  have he : x^m=(r:ℂ)^m := sub_eq_zero.mp (by simpa [radiusFactor] using h)
  have hn := congrArg norm he
  rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hn
  exact (pow_left_inj₀ (norm_nonneg x) hr.le hm.ne').mp hn

theorem radiusFactor_separable {r : ℝ} (hr : 0<r) {m : ℕ} (hm : 0<m) :
    (radiusFactor r m).Separable :=
  Polynomial.separable_X_pow_sub_C _ (by exact_mod_cast hm.ne')
    (pow_ne_zero _ (by exact_mod_cast hr.ne'))

theorem radiusFactors_coprime {r s : ℝ} (hr : 0<r) (hs : 0<s) (hrs : r≠s)
    {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    IsCoprime (radiusFactor r m) (radiusFactor s n) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2
  intro x
  simp only [Polynomial.coe_aeval_eq_eval]
  by_cases h : (radiusFactor r m).eval x=0
  · refine Or.inr fun h' => ?_
    exact hrs ((radiusFactor_norm hr hm h).symm.trans (radiusFactor_norm hs hn h'))
  · exact Or.inl h

theorem radiusFactor_normalized {r : ℝ} (hr : 0<r) (m : ℕ) :
    1 + C (-((r:ℂ)^m)⁻¹)*X^m =
      C (-((r:ℂ)^m)⁻¹)*radiusFactor r m := by
  unfold radiusFactor
  have hn : (r:ℂ)^m≠0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
  rw [mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ hn]
  simp only [map_neg,map_one,sub_neg_eq_add]
  rw [add_comm]

/-- The proposed distinct radii certify separability of the whole disjoint
cycle product, rather than only separate absence of multiple roots. -/
theorem all_radius_factors {J : Type*} [Fintype J] (r : J → ℝ) (m : J → ℕ)
    (hr : ∀ j, 0<r j) (hm : ∀ j, 0<m j) (hi : Function.Injective r) :
    (∏ j, radiusFactor (r j) (m j)).Separable ∧
      ∀ x : ℂ, (∏ j, radiusFactor (r j) (m j)).eval x=0 →
        x≠0 ∧ ∃! j : J, (radiusFactor (r j) (m j)).eval x=0 := by
  classical
  constructor
  · exact Polynomial.separable_prod
      (fun ⦃i j⦄ h => radiusFactors_coprime (hr i) (hr j) (hi.ne h) (hm i) (hm j))
      (fun j => radiusFactor_separable (hr j) (hm j))
  intro x hx
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hx
  obtain ⟨j,_,hj⟩ := hx
  have hxj := radiusFactor_norm (hr j) (hm j) hj
  refine ⟨?_,⟨j,hj,?_⟩⟩
  · intro h
    rw [h,norm_zero] at hxj
    exact (hr j).ne' hxj.symm
  · intro i hi'
    exact hi ((radiusFactor_norm (hr i) (hm i) hi').symm.trans hxj)

#print axioms radiusFactor_normalized
#print axioms all_radius_factors
end
end RectangularH3.FirstAxes.SixOne
