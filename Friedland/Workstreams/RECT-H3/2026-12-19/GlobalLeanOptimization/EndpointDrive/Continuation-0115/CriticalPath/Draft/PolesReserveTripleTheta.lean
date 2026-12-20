import FiveCorePolesQuotient
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.FiveCorePoles
open Matrix Module

/-- Read the actual integer stacked augmentation minor in characteristic
zero. The quotient-dual chart and an inverse over ℂ need not be computed. -/
theorem poles_stacked_triple_onto {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (A : Matrix I J ℤ) (cols : I → J)
    (inv : Matrix I I (ZMod 1009))
    (h : inv * (A.map (Int.castRingHom (ZMod 1009))).submatrix id cols = 1) :
    Function.Surjective (overC A).mulVec := by
  let M := A.submatrix id cols
  have hM : inv * M.map (Int.castRingHom (ZMod 1009)) = 1 := h
  have hmod : (M.map (Int.castRingHom (ZMod 1009))).det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det hM
    rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at he
    exact zero_ne_one he
  have hc := int_det_nonzero_of_mod (F := ℂ) M hmod
  have h1 : ((overC A).submatrix id cols).rank = Fintype.card I :=
    Matrix.rank_of_det_ne_zero hc
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_eq_card_basis (Pi.basisFun ℂ I)]
  exact le_antisymm (Submodule.finrank_le _) (h1 ▸ Matrix.rank_submatrix_le (overC A) id cols)

/-- Simultaneous fixed-θ equations at the two-disjoint-plane test point.
Lifts travel through the one original radial quotient F, not a different
quotient for each private row. The maps P₀,P₁ are the two triples of
descended augmentation covectors. -/
theorem poles_theta_at_two_planes
    {K X Q C W : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Q] [Module K Q]
    [AddCommGroup C] [Module K C] [AddCommGroup W] [Module K W]
    (F : X →ₗ[K] Q) (P₀ P₁ : Q →ₗ[K] C)
    (h₀ : Function.Surjective (P₀.comp F)) (h₁ : Function.Surjective (P₁.comp F))
    (g₀ g₁ : W →ₗ[K] C) :
    ∃ θ : W × W →ₗ[K] Q,
      P₀.comp (θ.comp (LinearMap.inl K W W)) = g₀ ∧
      P₁.comp (θ.comp (LinearMap.inr K W W)) = g₁ := by
  obtain ⟨s₀,hs₀⟩ := (P₀.comp F).exists_rightInverse_of_surjective h₀
  obtain ⟨s₁,hs₁⟩ := (P₁.comp F).exists_rightInverse_of_surjective h₁
  refine ⟨((F.comp s₀).comp g₀).coprod ((F.comp s₁).comp g₁),?_,?_⟩
  · ext x
    have hx := DFunLike.congr_fun hs₀ (g₀ x)
    simpa using hx
  · ext x
    have hx := DFunLike.congr_fun hs₁ (g₁ x)
    simpa using hx

#print axioms poles_stacked_triple_onto
#print axioms poles_theta_at_two_planes
end RectangularH3.FiveCorePoles
