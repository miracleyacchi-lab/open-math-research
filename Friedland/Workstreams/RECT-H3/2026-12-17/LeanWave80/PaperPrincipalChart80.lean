import PaperRationalThin80
import Mathlib.RingTheory.Localization.Away.Basic

/-! Evaluate only where the pivot denominator is nonzero. -/
namespace RectangularH3.Paper
open MvPolynomial
universe u
variable {K I O : Type u} [Field K]

abbrev Principal80 (D : MvPolynomial I K) := Localization.Away D

noncomputable def fractionEmbedding80 (D : MvPolynomial I K) (hD : D ≠ 0) :
    Principal80 D →ₐ[K] FractionRing (MvPolynomial I K) := by
  refine IsLocalization.Away.liftAlgHom D
    (f := IsScalarTower.toAlgHom K (MvPolynomial I K) (FractionRing (MvPolynomial I K))) ?_
  apply Ne.isUnit
  change algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) D ≠ 0
  exact fun h => hD ((IsFractionRing.injective (MvPolynomial I K) _)
    (h.trans (map_zero _).symm))

theorem fractionEmbedding_injective80 (D : MvPolynomial I K) (hD : D ≠ 0) :
    Function.Injective (fractionEmbedding80 D hD) := by
  let h := (IsFractionRing.injective (MvPolynomial I K) (FractionRing (MvPolynomial I K)))
  have hd : IsUnit (algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K)) D) :=
    Ne.isUnit (fun ht => hD (h (ht.trans (map_zero _).symm)))
  change Function.Injective (IsLocalization.Away.lift D (S := Principal80 D)
    (g := algebraMap (MvPolynomial I K) (FractionRing (MvPolynomial I K))) hd)
  unfold IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff (M := Submonoid.powers D)]
  intro x y
  constructor
  · intro hxy
    have hh := congrArg (fractionEmbedding80 D hD) hxy
    simpa [fractionEmbedding80] using hh
  · intro hxy
    exact congrArg _ (h hxy)

noncomputable def specialize80 (D : MvPolynomial I K) (x : I → K)
    (hx : aeval x D ≠ 0) : Principal80 D →ₐ[K] K :=
  IsLocalization.Away.liftAlgHom D (f := aeval x) (Ne.isUnit hx)

theorem thin_principal80 [Fintype I] [Fintype O] (D : MvPolynomial I K)
    (hD : D ≠ 0) (f : O → Principal80 D) (h : Fintype.card I < Fintype.card O) :
    ∃ p : MvPolynomial O K, p ≠ 0 ∧
      ∀ x : I → K, ∀ hx : aeval x D ≠ 0, aeval (specialize80 D x hx ∘ f) p = 0 := by
  obtain ⟨p,hp,hz⟩ := thin_rational_chart80
    (fractionEmbedding80 D hD) (fractionEmbedding_injective80 D hD) f h
  exact ⟨p,hp,fun x hx => hz (specialize80 D x hx)⟩

#print axioms thin_principal80
end RectangularH3.Paper
