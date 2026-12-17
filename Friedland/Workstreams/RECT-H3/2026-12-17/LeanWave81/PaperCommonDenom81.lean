import PaperLocalizedPivot81

/-! Use one determinant product for the whole set of cell constraints.
The other factors are numerator factors and add no free coordinates. -/
namespace RectangularH3.Paper
open MvPolynomial
universe u
variable {K I : Type u} [Field K]

noncomputable def fracOnProduct81 (D q num : MvPolynomial I K) : Principal80 D :=
  IsLocalization.Away.invSelf D * algebraMap _ _ (q * num)

theorem fracOnProduct_eval81 (D d q num : MvPolynomial I K) (hD : D = d*q)
    (x : I → K) (h : aeval x D ≠ 0) :
    specialize80 D x h (fracOnProduct81 D q num) = (aeval x d)⁻¹ * aeval x num := by
  have hdq : aeval x D = aeval x d * aeval x q := by rw [hD, map_mul]
  have hq : aeval x q ≠ 0 :=
    fun hq => h (by rw [hdq, hq, mul_zero])
  rw [fracOnProduct81, map_mul, specialize_inverse81, specialize_poly81, map_mul, hdq,
    mul_inv_rev]
  calc
    _ = (aeval x d)⁻¹ * ((aeval x q)⁻¹ * aeval x q) * aeval x num := by ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ hq, mul_one]

#print axioms fracOnProduct_eval81
end RectangularH3.Paper
