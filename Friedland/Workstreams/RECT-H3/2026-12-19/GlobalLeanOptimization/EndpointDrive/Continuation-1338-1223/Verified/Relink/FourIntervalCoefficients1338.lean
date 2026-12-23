import FourIntervalArithmetic1338
import Mathlib.Algebra.Polynomial.BigOperators
namespace RectangularH3.Four.V24
open scoped BigOperators Polynomial
open Polynomial
noncomputable section

/-- The polynomial for the columns actually touched by a single interval. -/
def intervalPoly1338 {l : ℕ} (X₀ : ℕ→Fin l→ℂ) (a w : ℕ) : Fin l→ℂ[X] :=
  fun i=>∑ j : Fin w,monomial j.val (X₀ (a+j.val) i)

theorem interval_poly_coeff1338 {l : ℕ} (X₀ : ℕ→Fin l→ℂ) (a w p : ℕ) (i : Fin l) :
    (intervalPoly1338 X₀ a w i).coeff p =
      if p<w then X₀ (a+p) i else 0 := by
  classical
  unfold intervalPoly1338
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  by_cases h : p<w
  · rw [if_pos h]
    let j : Fin w := ⟨p,h⟩
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro k _ hk
      exact if_neg (fun he=>hk (Fin.ext he))
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j _
    exact if_neg (by omega : j.val≠p)

theorem interval_poly_degree1338 {l : ℕ} (X₀ : ℕ→Fin l→ℂ) (a w : ℕ) (i : Fin l) :
    intervalPoly1338 X₀ a w i=0 ∨ (intervalPoly1338 X₀ a w i).natDegree<w := by
  by_cases hw : w=0
  · left;subst w;simp [intervalPoly1338]
  · right
    have hd : (intervalPoly1338 X₀ a w i).natDegree≤w-1 := by
      unfold intervalPoly1338
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    omega

/-- The final coefficient of the old interval and constant coefficient of
the new interval are the *same* original column at a genuine cut inside
a column. The end of a complete column has no shared coefficient. -/
theorem interval_poly_adjacent1338 {l a b c : ℕ} (hl:0<l) (hab:a<b)
    (_hbc:b<c) (hr : b%l≠0) (X₀ : ℕ→Fin l→ℂ) (i : Fin l) :
    (intervalPoly1338 X₀ (a/l) (intervalWidth1338 l a b) i).coeff
      (intervalWidth1338 l a b-1) =
    (intervalPoly1338 X₀ (b/l) (intervalWidth1338 l b c) i).coeff 0 := by
  rw [interval_poly_coeff1338,interval_poly_coeff1338,
    if_pos (by have := intervalWidth_pos1338 l a b;omega),if_pos (intervalWidth_pos1338 l b c)]
  rw [interval_last_column1338 hab,interval_shared_col1338 hl hr,add_zero]

#print axioms interval_poly_coeff1338
#print axioms interval_poly_degree1338
#print axioms interval_poly_adjacent1338
end
end RectangularH3.Four.V24
