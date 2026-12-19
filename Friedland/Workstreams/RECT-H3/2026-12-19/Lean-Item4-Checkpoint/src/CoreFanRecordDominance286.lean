import ContactOpen

/-! Align an actual record witness with a valid differential chart.
The density input is density of the chart's own image, not density of a
different realization space. The rank seed must belong to this same chart. -/
namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Matrix
open RectangularH3.Contact

variable {K σ τ I J : Type*} [Field K] [Infinite K] [Fintype I] [Fintype J]

omit [Infinite K] in
theorem fan_record_pullback_open286
    (D : MvPolynomial σ K) (rec : (σ → K) → (τ → K))
    (dense : ∀ P : MvPolynomial τ K, P ≠ 0 →
      ∃ x, eval x D ≠ 0 ∧ eval (rec x) P ≠ 0)
    (P : MvPolynomial τ K) (hp : P ≠ 0)
    (N : MvPolynomial σ K) (m : ℕ)
    (clear : ∀ x, eval x D ≠ 0 → eval x N = eval x D ^ m * eval (rec x) P) :
    Generic (fun x => eval x D ≠ 0 ∧ eval (rec x) P ≠ 0) := by
  obtain ⟨x,hx,hp'⟩ := dense P hp
  have hd : D ≠ 0 := by
    intro hz
    exact hx (by rw [hz,map_zero])
  have hn : N ≠ 0 := by
    intro hz
    have H := clear x hx
    rw [hz,map_zero] at H
    exact (mul_ne_zero (pow_ne_zero m hx) hp') H.symm
  refine ⟨D*N, mul_ne_zero hd hn, fun y hy => ?_⟩
  rw [map_mul] at hy
  have hyD := left_ne_zero_of_mul hy
  refine ⟨hyD, fun h => right_ne_zero_of_mul hy ?_⟩
  rw [clear y hyD,h,mul_zero]

/-- Rank and auxiliary record guards may be certified at different
parameters, but the resulting derivative is taken at one actual point
which satisfies all chart predicates and the target guard simultaneously. -/
theorem fan_record_aligned_derivative286
    (D : MvPolynomial σ K) (rec : (σ → K) → (τ → K))
    (dense : ∀ P : MvPolynomial τ K, P ≠ 0 →
      ∃ x, eval x D ≠ 0 ∧ eval (rec x) P ≠ 0)
    (P : MvPolynomial τ K) (hp : P ≠ 0)
    (N : MvPolynomial σ K) (m : ℕ)
    (clear : ∀ x, eval x D ≠ 0 → eval x N = eval x D ^ m * eval (rec x) P)
    (actual : (σ → K) → Prop) (hActual : Generic actual)
    (M : Matrix I J (MvPolynomial σ K))
    (drec : (σ → K) → Matrix I J K) (e : ℕ)
    (hDerivative : ∀ x, eval x D ≠ 0 →
      M.map (eval x) = eval x D ^ e • drec x)
    (seed : ∃ x, eval x D ≠ 0 ∧ Function.Surjective (drec x).mulVec) :
    ∃ x, actual x ∧ eval x D ≠ 0 ∧ eval (rec x) P ≠ 0 ∧
      Function.Surjective (drec x).mulVec := by
  classical
  have hSeed : ∃ x : σ → K, Function.Surjective (M.map (eval x)).mulVec := by
    obtain ⟨x,hx,hS⟩ := seed
    refine ⟨x, fun y => ?_⟩
    let d := eval x D ^ e
    have hd : d ≠ 0 := pow_ne_zero e hx
    obtain ⟨z,hz⟩ := hS (d⁻¹ • y)
    refine ⟨z, ?_⟩
    rw [hDerivative x hx, Matrix.smul_mulVec, hz]
    change d • (d⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
  obtain ⟨x,ha,⟨hd,hp'⟩,hs⟩ :=
    (hActual.and ((fan_record_pullback_open286 D rec dense P hp N m clear).and
      (generic_surjective M hSeed))).nonempty
  refine ⟨x,ha,hd,hp', fun y => ?_⟩
  let d := eval x D ^ e
  have hn : d ≠ 0 := pow_ne_zero e hd
  obtain ⟨z,hz⟩ := hs (d • y)
  refine ⟨z, ?_⟩
  rw [hDerivative x hd, Matrix.smul_mulVec] at hz
  have H := congrArg (fun v : I → K => d⁻¹ • v) hz
  simpa only [show eval x D ^ e = d from rfl, smul_smul, inv_mul_cancel₀ hn, one_smul] using H

#print axioms fan_record_pullback_open286
#print axioms fan_record_aligned_derivative286
end RectangularH3.FortyEight.SmallWide
