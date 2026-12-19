import CoreFanRecordDominance286
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Roots

/-! An onto derivative of the *full actual chart* suffices for the
polynomial density input; a separate global record realization is not
needed. The theorem requires strict differentiation of that very map. -/
namespace RectangularH3.FortyEight.SmallWide
open Set Filter MvPolynomial
open scoped Topology

theorem fan_poly_zero_of_eventually302 {τ : Type*} [Fintype τ]
    (F : MvPolynomial τ ℂ) (a : τ → ℂ)
    (hF : ∀ᶠ y in 𝓝 a, eval y F = 0) : F = 0 := by
  apply MvPolynomial.funext
  intro b
  rw [map_zero]
  let L : ℂ → τ → ℂ := fun t j => a j + t * (b j - a j)
  have hL : Continuous L := continuous_pi (fun j => continuous_const.add
    (continuous_id.mul continuous_const))
  have hLa : L 0 = a := funext fun j => by simp [L]
  have hLb : L 1 = b := funext fun j => by simp [L]
  have h₀ : Tendsto L (𝓝 0) (𝓝 a) := hLa ▸ hL.continuousAt
  let p := eval₂ Polynomial.C
    (fun j => Polynomial.C (a j) + Polynomial.X * Polynomial.C (b j-a j)) F
  have he (t : ℂ) : p.eval t = eval (L t) F := by
    change Polynomial.eval t (eval₂ Polynomial.C _ F) = _
    rw [MvPolynomial.polynomial_eval_eval₂]
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
      ext z
      exact Polynomial.eval_C
    rw [hC]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rfl
  have hp : ∀ᶠ t in 𝓝 (0 : ℂ), p.IsRoot t := by
    filter_upwards [h₀.eventually hF] with t ht
    exact (he t).trans ht
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p (infinite_of_mem_nhds 0 hp)
  rw [← hLb, ← he, hp0, Polynomial.eval_zero]

theorem fan_record_dense_of_surjective_seed302 {σ τ : Type*}
    [Fintype σ] [Fintype τ]
    (rec : (σ → ℂ) → (τ → ℂ)) (x : σ → ℂ)
    (D : MvPolynomial σ ℂ) (hD : ∀ᶠ z in 𝓝 x, eval z D ≠ 0)
    (J : (σ → ℂ) →L[ℂ] (τ → ℂ)) (hJ : J.range = ⊤)
    (hd : HasStrictFDerivAt rec J x) :
    ∀ P : MvPolynomial τ ℂ, P ≠ 0 →
      ∃ z, eval z D ≠ 0 ∧ eval (rec z) P ≠ 0 := by
  intro P hp
  by_contra! hn
  apply hp
  apply fan_poly_zero_of_eventually302 P (rec x)
  rw [← hd.map_nhds_eq_of_surj hJ]
  exact Filter.eventually_map.mpr (hD.mono hn)

#print axioms fan_poly_zero_of_eventually302
#print axioms fan_record_dense_of_surjective_seed302
end RectangularH3.FortyEight.SmallWide
