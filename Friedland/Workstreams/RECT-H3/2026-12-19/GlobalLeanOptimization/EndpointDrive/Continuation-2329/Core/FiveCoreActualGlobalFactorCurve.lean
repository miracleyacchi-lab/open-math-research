import FiveCoreActualGlobalJetChart
import FiveCoreActualChartPolynomialJet

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix Polynomial
open scoped BigOperators

private noncomputable def actualAffineFactor (u du : ℂ) : ℂ[X] :=
  Polynomial.C u + Polynomial.C du * Polynomial.X

noncomputable def actualRadialCurve {a b R : ℕ}
    (X U : Fin R → Fin a → ℂ) (Y V : Fin R → Fin b → ℂ) :
    Matrix (Fin a × Fin b) (Fin R) ℂ[X] :=
  fun (i,j) k => actualAffineFactor (X k i) (U k i) * actualAffineFactor (Y k j) (V k j)

private theorem coeff_one_mul_chart (p q : ℂ[X]) :
    (p*q).coeff 1 = p.coeff 0*q.coeff 1 + p.coeff 1*q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  rw [show Finset.antidiagonal (1:ℕ) = {(0,1),(1,0)} from by decide]
  simp

theorem actualRadialCurve_eval_zero {a b R : ℕ}
    (X U : Fin R → Fin a → ℂ) (Y V : Fin R → Fin b → ℂ) :
    (actualRadialCurve X U Y V).map (Polynomial.evalRingHom 0) = radialColumns X Y := by
  apply Matrix.ext
  rintro ⟨i,j⟩ k
  change Polynomial.eval 0 (actualAffineFactor (X k i) (U k i) *
    actualAffineFactor (Y k j) (V k j)) = X k i * Y k j
  simp [actualAffineFactor]

theorem actualRadialCurve_linear_coeff {a b R : ℕ}
    (X U : Fin R → Fin a → ℂ) (Y V : Fin R → Fin b → ℂ) :
    (actualRadialCurve X U Y V).map (fun p => p.coeff 1) = radialDiff X U Y V := by
  apply Matrix.ext
  rintro ⟨i,j⟩ k
  change (actualAffineFactor (X k i) (U k i) *
    actualAffineFactor (Y k j) (V k j)).coeff 1 = U k i*Y k j+X k i*V k j
  rw [coeff_one_mul_chart]
  simp [actualAffineFactor,add_comm]

/-- Any original factor velocities, including cross-block velocities,
give an actual polynomial family through the SAME quotient P and a
first jet satisfying the original differentiated radial identity. -/
theorem actual_global_factor_quotient_jet {a b H R : ℕ}
    (X U : Fin R → Fin a → ℂ) (Y V : Fin R → Fin b → ℂ)
    (P : Matrix (Fin H) (Fin a × Fin b) ℂ)
    (L : Matrix (Fin R) (Fin a × Fin b) ℂ)
    (hP : P * radialColumns X Y = 0) (hL : L * radialColumns X Y = 1) :
    ∃ F : Matrix (Fin H) (Fin a × Fin b) ℂ[X],
      F.map (Polynomial.evalRingHom 0) = P ∧
      F * actualRadialCurve X U Y V = 0 ∧
      (F.map (fun p => p.coeff 1)) * radialColumns X Y + P * radialDiff X U Y V = 0 := by
  let A := actualRadialCurve X U Y V
  let F := actualGlobalJetChart P L A
  have h0 := actualRadialCurve_eval_zero X U Y V
  have h1 := actualRadialCurve_linear_coeff X U Y V
  have hF := actualGlobalJetChart_eval_zero P L (radialColumns X Y) A h0 hP hL
  have hz := actualGlobalJetChart_annihilate P L A
  refine ⟨F,hF,hz,?_⟩
  have he : (fun p : ℂ[X] => p.coeff 0) = ⇑(Polynomial.evalRingHom 0) :=
    funext (fun p => p.coeff_zero_eq_eval_zero)
  have h00 : A.map (fun p => p.coeff 0) = radialColumns X Y := by rw [he]; exact h0
  have hF0 : F.map (fun p => p.coeff 0) = P := by rw [he]; exact hF
  rw [← h00,← hF0,← h1]
  apply Matrix.ext
  intro i j
  have HJ := congrArg (fun (M : Matrix (Fin H) (Fin R) ℂ[X]) => (M i j).coeff 1) hz
  change (∑ k, F i k * A k j).coeff 1 = (0 : ℂ[X]).coeff 1 at HJ
  simp only [Polynomial.finsetSum_coeff,coeff_one_mul_chart,Finset.sum_add_distrib,coeff_zero] at HJ
  change (∑ k, (F i k).coeff 1 * (A k j).coeff 0) +
    (∑ k, (F i k).coeff 0 * (A k j).coeff 1) = 0
  simpa only [add_comm] using HJ

#print axioms actual_global_factor_quotient_jet
end RectangularH3.FiveCorePoles.Cotangent
