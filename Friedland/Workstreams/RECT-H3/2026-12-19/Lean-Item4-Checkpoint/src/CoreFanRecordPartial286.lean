import CoreFanRecordJacobian286
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Relate the formal record Jacobian to ordinary directional derivatives
of the same readout, with all other source coordinates held fixed. -/
namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial

variable {K σ τ : Type*} [NontriviallyNormedField K] [DecidableEq σ]

theorem fanRecordPolyPartial286 (x : σ → K) (j : σ) (P : MvPolynomial σ K) :
    HasDerivAt (fun t => eval (Function.update x j t) P)
      (eval x (pderiv j P)) (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const (x j) a
  | add p q hp hq =>
    simp only [map_add]
    exact HasDerivAt.add hp hq
  | mul_X p i hp =>
    have hX : HasDerivAt (fun t => eval (Function.update x j t) (X i))
        (eval x (pderiv j (X i))) (x j) := by
      by_cases e : i = j
      · subst i
        simpa only [eval_X, Function.update_self, pderiv_X_self, map_one] using
          (hasDerivAt_id' (x j))
      · simpa only [eval_X, Function.update_of_ne e, pderiv_X_of_ne e, map_zero] using
          hasDerivAt_const (x j) (x i)
    have hx : Function.update x j (x j) = x := Function.update_eq_self j x
    simp only [map_mul, pderiv_mul, map_add]
    have hm := hp.mul hX
    rw [hx] at hm
    exact hm

theorem fanRecordCoordinatePartial286 (D : MvPolynomial σ K) (A : τ → MvPolynomial σ K)
    (x : σ → K) (j : σ) (i : τ) (h : eval x D ≠ 0) :
    HasDerivAt (fun t => eval (Function.update x j t) (A i) / eval (Function.update x j t) D)
      (fanRecordJac286 D A x i j) (x j) := by
  have h0 : Function.update x j (x j) = x := Function.update_eq_self j x
  simpa only [fanRecordJac286,h0,mul_comm] using
    (fanRecordPolyPartial286 x j (A i)).fun_div (fanRecordPolyPartial286 x j D)
      (by simpa only [h0] using h)

#print axioms fanRecordCoordinatePartial286
end RectangularH3.FortyEight.SmallWide
