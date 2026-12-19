import CoreFanPhysicalFracRank422
import CoreFanPhysicalDerivJac423

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section

/-- Final Etale-independent bridge: once dual derivations are supplied
by the field-theoretic step, get the complex specialization needed by
the literal chart. -/
theorem physical_dual_fraction_seed424 {σ τ : Type*} [Fintype σ] [Fintype τ]
    (D : MvPolynomial σ ℂ) (A : τ → MvPolynomial σ ℂ) (hD : D ≠ 0)
    (dual : let K := FractionRing (MvPolynomial σ ℂ)
      let f := algebraMap (MvPolynomial σ ℂ) K
      ∀ y : τ → K, ∃ δ : Derivation ℂ K K, ∀ i, δ (f (A i) / f D) = y i) :
    ∃ x, eval x D ≠ 0 ∧ Function.Surjective (fanRecordJac286 D A x).mulVec := by
  let R := MvPolynomial σ ℂ
  let K := FractionRing R
  let f : R →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ R K
  have hdf : f D ≠ 0 := by
    intro hz
    exact hD (IsFractionRing.injective R K (hz.trans (map_zero f).symm))
  exact physical_fraction_jac_rank_seed422 D A hD
    (physical_deriv_dual_jac_onto423 f D A hdf dual)

#print axioms physical_dual_fraction_seed424
end
end RectangularH3.FortyEight.SmallWide
