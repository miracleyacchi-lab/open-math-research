import SwapChart
import SwitchLinear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Fill the omitted-coefficient summand to obtain literally invertible
coordinates. Replacing the exclusive column has no effect on the
subspace with its two coefficients zero. -/
namespace RectangularH3.Four.SwapChart
open MvPolynomial
noncomputable section

variable {x y b : ℕ} {D : GroupSizes x y b} (P : SwapChart D)

abbrev Missing := { p : Slots x y // p ∉ Set.range P.chosen }
abbrev Codes := D.Checked ⊕ P.Missing

def coeffMap (g : D.Vars → ℂ) : Coeff (Stamps x y) →ₗ[ℂ] (P.Codes → ℂ) where
  toFun u p := p.elim (((P.basisM).map (eval g)).mulVec u) (fun j => u j.val)
  map_add' u v := by
    funext p
    rcases p with i|i
    · exact congrFun (((P.basisM).map (eval g)).mulVecLin.map_add u v) i
    · rfl
  map_smul' t u := by
    funext p
    rcases p with i|i
    · exact congrFun (((P.basisM).map (eval g)).mulVecLin.map_smul t u) i
    · rfl

theorem coeffMap_injective (g : D.Vars → ℂ)
    (h : Function.Injective ((P.selectedM).map (eval g)).mulVec) :
    Function.Injective (P.coeffMap g) := by
  classical
  intro u v huv
  have hz : P.coeffMap g (u-v) = 0 := by rw [map_sub,huv,sub_self]
  let t := u-v
  have hc (j : P.Missing) : t j.val = 0 := congrFun hz (.inr j)
  have hh : ((P.selectedM).map (eval g)).mulVec (fun i => t (P.chosen i)) = 0 := by
    funext i
    refine Eq.trans ?_ (congrFun hz (.inl i))
    change (∑ j : D.Checked, eval g (P.selectedM i j)*t (P.chosen j)) =
      ∑ p : Slots x y, eval g (P.basisM i p)*t p
    apply Fintype.sum_of_injective P.chosen P.chosen.injective
    · intro p hp
      rw [hc ⟨p,hp⟩,mul_zero]
    · intro j; rfl
  have ht (j : D.Checked) : t (P.chosen j) = 0 :=
    congrFun (h (hh.trans (Matrix.mulVec_zero _).symm)) j
  apply sub_eq_zero.mp
  funext p
  by_cases hp : p ∈ Set.range P.chosen
  · obtain ⟨j,rfl⟩ := hp
    exact ht j
  · exact hc ⟨p,hp⟩

def codeMatch : P.Codes ≃ Slots x y := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective P.chosen P.chosen.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range P.chosen))

theorem coeffMap_surjective (g : D.Vars → ℂ)
    (h : Function.Injective ((P.selectedM).map (eval g)).mulVec) :
    Function.Surjective (P.coeffMap g) := by
  let e := LinearEquiv.funCongrLeft ℂ ℂ P.codeMatch.symm
  have he : Function.Surjective (e.toLinearMap.comp (P.coeffMap g)) :=
    LinearMap.surjective_of_injective (e.injective.comp (P.coeffMap_injective g h))
  intro y
  obtain ⟨z,hz⟩ := he (e y)
  exact ⟨z,e.injective hz⟩

def coeffIso (g : D.Vars → ℂ)
    (h : Function.Injective ((P.selectedM).map (eval g)).mulVec) :
    Coeff (Stamps x y) ≃ₗ[ℂ] (P.Codes → ℂ) :=
  LinearEquiv.ofBijective (P.coeffMap g) ⟨P.coeffMap_injective g h,P.coeffMap_surjective g h⟩

theorem basis_same_stamp (Q : SwapChart D) (i : D.Checked) (q : Slots x y)
    (h : P.stamp q.1 = Q.stamp q.1) :
    P.basisM i q = Q.basisM i q := by
  unfold basisM
  rw [h]

#print axioms coeffMap_surjective
end
end RectangularH3.Four.SwapChart
