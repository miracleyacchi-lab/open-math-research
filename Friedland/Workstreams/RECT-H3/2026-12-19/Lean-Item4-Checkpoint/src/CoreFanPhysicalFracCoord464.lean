import CoreFanPhysicalFracLift463
import CoreFanPhysicalDerivJac423

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial
noncomputable section

/-- Coordinate derivations on a pure transcendental field, constructed
using only elementary localization and ordinary polynomial partials. -/
theorem physical_fraction_coord_deriv464 {σ : Type*} [DecidableEq σ] (i : σ) :
    let R := MvPolynomial σ ℂ
    let K := FractionRing R
    ∃ e : Derivation ℂ K K, ∀ (j : σ), e (algebraMap R K (X j)) =
      if i=j then 1 else 0 := by
  let R := MvPolynomial σ ℂ
  let K := FractionRing R
  let d : Derivation ℂ R K :=
    Derivation.llcomp (Algebra.linearMap R K) (pderiv i)
  obtain ⟨e,he⟩ := physical_frac_deriv_lift463 d
  refine ⟨e,fun j => ?_⟩
  rw [he]
  change algebraMap R K (pderiv i (X j)) = _
  by_cases h : i=j
  · subst j; simp [pderiv_X]
  · simp [pderiv_X,h]

#print axioms physical_fraction_coord_deriv464
end
end RectangularH3.FortyEight.SmallWide
