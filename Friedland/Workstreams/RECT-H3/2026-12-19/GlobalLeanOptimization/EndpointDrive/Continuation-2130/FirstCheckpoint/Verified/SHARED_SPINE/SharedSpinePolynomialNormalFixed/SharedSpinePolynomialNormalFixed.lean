import SharedSpinePolynomialRankCurve
import SharedSpinePolynomialContact

namespace RectangularH3.SharedSpine.Literal
open Module LinearMap Polynomial
open scoped BigOperators

/-- Literal coefficient-array normal as C → (A⊗B)* on the original
standard coordinates. Its output is evaluated on the original pair matrix. -/
noncomputable def rawNormalCoeff {a b c : ℕ} (i : RawIndex a b c) :
    (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b) :=
  (LinearMap.proj i.2.2 : (Fin c → ℂ) →ₗ[ℂ] ℂ).smulRight
    ((LinearMap.proj i.2.1 : (Fin b → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.proj i.1 : Pair a b →ₗ[ℂ] (Fin b → ℂ)))

noncomputable def rawNormal {a b c : ℕ} (N : RawIndex a b c → ℂ) :
    (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b) :=
  ∑ i, N i • rawNormalCoeff i

theorem rawNormal_apply {a b c : ℕ} (N : RawIndex a b c → ℂ)
    (e : Fin c → ℂ) (v : Pair a b) :
    rawNormal N e v = ∑ i, N i * (v i.1 i.2.1 * e i.2.2) := by
  simp only [rawNormal, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    rawNormalCoeff, LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Polynomial coordinates of the same literal normal curve, including
after any adapted basis test l on its original form space. -/
theorem rawNormal_polynomial_probe {a b c : ℕ} (N : RawIndex a b c → ℂ[X])
    (u : Fin c → ℂ) (l : Dual ℂ (Dual ℂ (Pair a b))) :
    ∃ q : ℂ[X], (∀ t : ℂ, q.eval t = l (rawNormal (fun i => (N i).eval t) u)) ∧
      q.coeff 1 = l (rawNormal (fun i => (N i).coeff 1) u) := by
  refine ⟨∑ i, Polynomial.C (l (rawNormalCoeff i u)) * N i,?_,?_⟩
  · intro t
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      rawNormal, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, rawNormal, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The hfixed needed by the original differentiated normal pairing:
a polynomial chosen normal whose rank nowhere exceeds its base rank
has zero first coefficient against the base pure lift e⊗v, when
e∈ker T(0) and v annihilates image T(0). This handles nonlinear paths. -/
theorem rank_bounded_literal_normal_hfixed {a b c : ℕ}
    (N M : RawIndex a b c → ℂ[X]) (e : Fin c → ℂ) (v : Pair a b)
    (hrank : ∀ t : ℂ,
      finrank ℂ (LinearMap.range (rawNormal (fun i => (N i).eval t))) ≤
      finrank ℂ (LinearMap.range (rawNormal (fun i => (N i).eval 0))))
    (he : e ∈ LinearMap.ker (rawNormal (fun i => (N i).eval 0)))
    (hv : ∀ F ∈ LinearMap.range (rawNormal (fun i => (N i).eval 0)), F v = 0)
    (hbase : ∀ i, (M i).coeff 0 = v i.1 i.2.1 * e i.2.2) :
    ∑ i, (N i).coeff 1 * (M i).coeff 0 = 0 := by
  have hG := polynomial_rank_curve_maps_ker
    (fun t => rawNormal (fun i => (N i).eval t))
    (rawNormal (fun i => (N i).coeff 1))
    (rawNormal_polynomial_probe N) hrank he
  have h := hv _ hG
  rw [rawNormal_apply] at h
  simpa only [hbase] using h

#print axioms rank_bounded_literal_normal_hfixed
end RectangularH3.SharedSpine.Literal
