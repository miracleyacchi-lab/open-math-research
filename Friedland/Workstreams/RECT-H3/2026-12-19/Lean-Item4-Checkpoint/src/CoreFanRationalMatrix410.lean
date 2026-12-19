import CoreFanMotionRationalFree315

/-! A common-denominator polynomial realization of a whole matrix
readout on the actual rational Gram arc. Every row sees the same
scalar, so enlarging a stack or specializing its kernel does not
quietly change the curve. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section

theorem rational_matrix_numerator410 {I J σ : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J (MvPolynomial σ ℂ)) (x : ℂ → σ → ℂ)
    (p q : σ → Polynomial ℂ) (e : Polynomial ℂ) (_he : e.eval 0≠0)
    (hQ : ∀ i, (q i).eval 0≠0)
    (hCoord : ∀ t, e.eval t≠0 → ∀ i, (q i).eval t*x t i=(p i).eval t) :
    ∃ (N : Matrix I J (Polynomial ℂ)) (D : Polynomial ℂ),
      D.eval 0≠0 ∧ ∀ t, (e*D).eval t≠0 →
        (N.map (Polynomial.evalRingHom t))=D.eval t • A.map (eval (x t)) := by
  classical
  choose U V hV hEval using fun a : I × J =>
    rational_polynomial_eval315 (A a.1 a.2) x p q e hQ hCoord
  let D := ∏ a : I × J, V a
  let N : Matrix I J (Polynomial ℂ) := fun i j =>
    U (i,j) * ∏ a ∈ Finset.univ.erase (i,j), V a
  have hD0 : D.eval 0≠0 := by
    rw [show D.eval 0 = ∏ a : I × J, (V a).eval 0 from
      map_prod (Polynomial.evalRingHom 0) V Finset.univ]
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => hV a)
  refine ⟨N,D,hD0,?_⟩
  intro t ht
  have heT : e.eval t≠0 := left_ne_zero_of_mul (by rwa [← Polynomial.eval_mul])
  ext i j
  let a : I × J := (i,j)
  have hProd : V a * (∏ b ∈ Finset.univ.erase a, V b) = D := by
    simpa only [D] using Finset.mul_prod_erase Finset.univ V (Finset.mem_univ a)
  change (U a * ∏ b ∈ Finset.univ.erase a, V b).eval t=D.eval t * eval (x t) (A i j)
  rw [Polynomial.eval_mul,hEval a t heT,mul_right_comm,← Polynomial.eval_mul,hProd]

#print axioms rational_matrix_numerator410
end
end RectangularH3.FortyEight.SmallWide
