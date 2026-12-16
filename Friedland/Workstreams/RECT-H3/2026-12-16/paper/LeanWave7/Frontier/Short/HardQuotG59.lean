import JointHardMarksG59
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℂ

def oldSpace {I : Type*} (y : I → Vec n) : Submodule ℂ (Vec n) :=
  Submodule.span ℂ (Set.range y)

theorem quotient_dim {I : Type*} [Fintype I] (y : I → Vec n)
    (h : LinearIndependent ℂ y) :
    Module.finrank ℂ (Vec n ⧸ oldSpace y) = n - Fintype.card I := by
  have hd := Submodule.finrank_quotient_add_finrank (oldSpace y)
  have hy : Module.finrank ℂ (oldSpace y) = Fintype.card I := finrank_span_eq_card h
  rw [hy] at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  omega

def qcoord {I : Type*} [Fintype I] (y : I → Vec n) (h : LinearIndependent ℂ y) :
    (Vec n ⧸ oldSpace y) ≃ₗ[ℂ] Vec (n-Fintype.card I) :=
  (Module.finBasisOfFinrankEq ℂ _ (quotient_dim y h)).equivFun

def qmap {I : Type*} [Fintype I] (y : I → Vec n) (h : LinearIndependent ℂ y) :
    Vec n →ₗ[ℂ] Vec (n-Fintype.card I) :=
  (qcoord y h).toLinearMap.comp (oldSpace y).mkQ

theorem qmap_surj {I : Type*} [Fintype I] (y : I → Vec n) (h : LinearIndependent ℂ y) :
    Function.Surjective (qmap y h) :=
  (qcoord y h).surjective.comp ((oldSpace y).mkQ_surjective)

theorem qmap_zero_iff {I : Type*} [Fintype I] (y : I → Vec n) (h : LinearIndependent ℂ y) (x) :
    qmap y h x = 0 ↔ x ∈ oldSpace y := by
  have H : (oldSpace y).mkQ x = 0 ↔ x ∈ oldSpace y := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  rw [← H]
  change qcoord y h ((oldSpace y).mkQ x) = 0 ↔ _
  rw [← map_zero (qcoord y h), (qcoord y h).injective.eq_iff]

#print axioms quotient_dim
#print axioms qmap_surj
#print axioms qmap_zero_iff
end
end RectangularH3.G59
