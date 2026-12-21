import CyclicCofactorRead2342
import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace RectangularH3.G29OneTarget
open Matrix
open scoped BigOperators

theorem append_independent_via_quotient0005 {I J U W : Type*}
    [Fintype I] [Fintype J] [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (Q : U →ₗ[ℂ] W) (x : I → U) (y : J → U)
    (hx : LinearIndependent ℂ x) (hz : ∀ i, Q (x i) = 0)
    (hy : LinearIndependent ℂ (fun j => Q (y j))) :
    LinearIndependent ℂ (Sum.elim x y) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw
  rw [Fintype.sum_sum_type] at hw
  simp only [Sum.elim_inl, Sum.elim_inr] at hw
  have hwj : ∀ j, w (.inr j) = 0 := by
    apply Fintype.linearIndependent_iff.mp hy
    have he := congrArg Q hw
    simpa only [map_add, map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero, zero_add, map_zero] using he
  have hwi : ∀ i, w (.inl i) = 0 := by
    apply Fintype.linearIndependent_iff.mp hx
    simpa only [hwj, zero_smul, Finset.sum_const_zero, add_zero] using hw
  intro j
  rcases j with j|j
  · exact hwi j
  · exact hwj j

theorem native_det_of_local_pivot0005 {W : Type*} [AddCommGroup W] [Module ℂ W]
    (Y : Fin 608 → Fin 47 → ℂ) (i : Fin 25) (Q : (Fin 47 → ℂ) →ₗ[ℂ] W)
    (hx : LinearIndependent ℂ (fun j : EIdx2320 i => Y (nativeLabel (ownerNext2320 i) j)))
    (hz : ∀ j : EIdx2320 i, Q (Y (nativeLabel (ownerNext2320 i) j)) = 0)
    (hy : LinearIndependent ℂ (fun j : IIdx2320 i =>
      Q (Y (nativeLabel i (ownSplit2320 i (.inl j)))))) :
    (nativePivot2320 Y i).det ≠ 0 := by
  have H := append_independent_via_quotient0005 Q
    (fun j : EIdx2320 i => Y (nativeLabel (ownerNext2320 i) j))
    (fun j : IIdx2320 i => Y (nativeLabel i (ownSplit2320 i (.inl j)))) hx hz hy
  let e : (Fin 47 → ℂ) ≃ₗ[ℂ] ((EIdx2320 i ⊕ IIdx2320 i) → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ (pivotRows2320 i)
  have h' := H.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  have hcols : LinearIndependent ℂ (nativePivot2320 Y i).col := by
    convert h' using 1
    funext j l
    rcases j with j|j <;> rfl
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero

#print axioms native_det_of_local_pivot0005
end RectangularH3.G29OneTarget
