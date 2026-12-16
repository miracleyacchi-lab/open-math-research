import PaperArcSolve65
open scoped Polynomial
namespace RectangularH3.PaperArc65
variable {K : Type*} [Field K]
noncomputable def normalProduct (p q : K[X]) : K[X] :=
  Polynomial.C ((p.eval 0 * q.eval 0)⁻¹) * (p * q)
theorem normalProduct_origin {p q : K[X]} (hp : p.eval 0 ≠ 0) (hq : q.eval 0 ≠ 0) :
    (normalProduct p q).eval 0 = 1 := by
  simp only [normalProduct, Polynomial.eval_mul, Polynomial.eval_C]
  exact inv_mul_cancel₀ (mul_ne_zero hp hq)
theorem normalProduct_factors {p q : K[X]} {t : K}
    (h : (normalProduct p q).eval t ≠ 0) : p.eval t ≠ 0 ∧ q.eval t ≠ 0 := by
  have hpq : (p*q).eval t ≠ 0 := by
    intro hn
    apply h
    simp only [normalProduct, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Polynomial.eval_mul] at hn
    rw [hn,mul_zero]
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at hpq
  exact hpq
#print axioms normalProduct_origin
#print axioms normalProduct_factors
end RectangularH3.PaperArc65
