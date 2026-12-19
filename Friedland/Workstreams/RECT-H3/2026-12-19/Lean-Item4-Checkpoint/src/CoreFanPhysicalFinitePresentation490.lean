import CoreFanPhysicalPrimitiveAdapter487
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.PrimitiveElement

namespace RectangularH3.FortyEight.SmallWide
noncomputable section
open MvPolynomial

/-- Algebraic independence of rational outputs gives arbitrary dual derivatives
in the original rational input field, by a finite separable presentation. -/
theorem physical_dual_of_independent490 {σ I : Type*}
    [Finite σ] [Fintype I] [DecidableEq I]
    (x : I → FractionRing (MvPolynomial σ ℂ))
    (hx : AlgebraicIndependent ℂ x) :
    ∀ y : I → FractionRing (MvPolynomial σ ℂ),
      ∃ E : Derivation ℂ (FractionRing (MvPolynomial σ ℂ))
        (FractionRing (MvPolynomial σ ℂ)), ∀ i, E (x i) = y i := by
  classical
  let L := FractionRing (MvPolynomial σ ℂ)
  obtain ⟨T,hT,hb⟩ := exists_isTranscendenceBasis_superset hx.coe_range
  let w : T → L := Subtype.val
  let R := MvPolynomial T ℂ
  let K := FractionRing R
  let e : R →ₐ[ℂ] L := MvPolynomial.aeval w
  let : Algebra R L := e.toRingHom.toAlgebra
  let : IsScalarTower ℂ R L := IsScalarTower.of_algebraMap_eq fun c => (e.commutes c).symm
  let : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 hb.1
  let : Algebra K L := FractionRing.liftAlgebra R L
  let : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  let : IsScalarTower ℂ K L := IsScalarTower.to₁₃₄ ℂ R K L
  have hR : Algebra.IsAlgebraic R L := by
    let S := Algebra.adjoin ℂ (Set.range w)
    let q : R ≃ₐ[ℂ] S := hb.1.aevalEquiv
    have hs : Algebra.IsAlgebraic S L := hb.isAlgebraic
    exact (Algebra.isAlgebraic_ringHom_iff_of_comp_eq q (RingEquiv.refl L)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hs
  have : Algebra.IsAlgebraic K L :=
    Algebra.IsAlgebraic.extendScalars (R := R) (IsFractionRing.injective R K)
  have : FiniteDimensional K L :=
    physical_ambient_finite486 (K := K)
      (fun i => (Algebra.IsAlgebraic.isAlgebraic (R := K) _).isIntegral)
  have : CharZero K := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℂ)
    apply (algebraMap ℂ K).injective
    simpa only [map_natCast] using h⟩
  have : Algebra.IsSeparable K L := inferInstance
  obtain ⟨z,hz⟩ := Field.exists_primitive_element K L
  have hz' : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
  let ii : I ↪ T := ⟨fun i => ⟨x i,hT ⟨i,rfl⟩⟩,
    fun _ _ h => hx.injective (congrArg Subtype.val h)⟩
  apply physical_dual_tower466 ii x _ z hz' (physical_primitive_aeval487 z hz' hz)
  intro i
  rw [← IsScalarTower.algebraMap_apply R K L]
  exact (MvPolynomial.aeval_X (f := w) (ii i)).symm

#print axioms physical_dual_of_independent490
end
end RectangularH3.FortyEight.SmallWide
