import CoreFanPhysicalDerivSimpleLift461
import CoreFanPhysicalFracCoord464
import CoreFanPhysicalDualCombine465

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Polynomial
noncomputable section

/-- Prescribe derivation values on selected transcendence coordinates
in an ambient simple algebraic extension. The unresolved input is
the field presentation, not differential extension. -/
theorem physical_dual_tower466 {σ I L : Type*}
    [DecidableEq σ] [Fintype I] [DecidableEq I] [Field L] [Algebra ℂ L]
    [Algebra (FractionRing (MvPolynomial σ ℂ)) L]
    [IsScalarTower ℂ (FractionRing (MvPolynomial σ ℂ)) L]
    (idx : I ↪ σ) (x : I → L)
    (hX : ∀ i, x i = algebraMap (FractionRing (MvPolynomial σ ℂ)) L
      (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (MvPolynomial.X (idx i))))
    (z : L) (hz : IsIntegral (FractionRing (MvPolynomial σ ℂ)) z)
    (hs : Function.Surjective (Polynomial.aeval z : Polynomial (FractionRing (MvPolynomial σ ℂ))
      →ₐ[FractionRing (MvPolynomial σ ℂ)] L)) :
    ∀ y : I → L, ∃ E : Derivation ℂ L L, ∀ i, E (x i)=y i := by
  let R := MvPolynomial σ ℂ
  let K := FractionRing R
  let _ : CharZero K := ⟨by
    intro m n h
    apply Nat.cast_injective (R:=ℂ)
    apply (algebraMap ℂ K).injective
    simpa only [map_natCast] using h⟩
  have dual (i : I) : ∃ d : Derivation ℂ L L, ∀ j, d (x j)=if i=j then 1 else 0 := by
    obtain ⟨e,he⟩ := physical_fraction_coord_deriv464 (idx i)
    let d := Derivation.llcomp (Algebra.linearMap K L) e
    obtain ⟨E,hE⟩ := physical_deriv_simple_lift461 z hz hs d
    refine ⟨E,fun j => ?_⟩
    rw [hX,hE]
    change algebraMap K L (e (algebraMap R K (MvPolynomial.X (idx j)))) = _
    rw [he]
    by_cases hij : i=j
    · subst j; simp
    · simp [hij]
  choose d hd using dual
  exact physical_dual_combine465 x d hd

#print axioms physical_dual_tower466
end
end RectangularH3.FortyEight.SmallWide
