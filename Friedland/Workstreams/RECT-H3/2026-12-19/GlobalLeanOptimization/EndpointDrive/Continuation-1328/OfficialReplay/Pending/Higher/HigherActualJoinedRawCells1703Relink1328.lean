import HigherActualJoinedTensor1552Relink1328
import HigherRetainedRawCoordinate1139
import SharedSpineScalarRawProductRoster

namespace RectangularH3.LowDeficit
open Matrix LinearMap TensorProduct
open RectangularH3.FiveCorePoles.Cotangent RectangularH3.SharedSpine.Literal
open scoped TensorProduct

/-- The original scalar/core split on the right, with the scalar marks
occupying exactly the distinguished coordinates of ey. -/
noncomputable def higherRawRight1703 {H J : Type} {b : ℕ} (ey : H ⊕ J ≃ Fin b) :
    ((J → ℂ) × (H → ℂ)) ≃ₗ[ℂ] (Fin b → ℂ) :=
  (LinearEquiv.prodComm ℂ _ _).trans ((LinearEquiv.sumArrowLequivProdArrow H J ℂ ℂ).symm.trans
    (LinearEquiv.funCongrLeft ℂ ℂ ey.symm))

/-- One quotient on literal pair coordinates; no new point is chosen. -/
noncomputable def higherActualJoinedRaw1703
    {H I J : Type} [Fintype H] [Fintype I] [DecidableEq (H ⊕ I)]
    {a b E : ℕ} (ex : H ⊕ I ≃ Fin a) (ey : H ⊕ J ≃ Fin b)
    (G : H ⊕ I → (J → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (C : H ⊕ I → (H → ℂ) →ₗ[ℂ] (Fin E → ℂ)) :
    Pair a b →ₗ[ℂ] (Fin E → ℂ) :=
  (higher_t0_quotient G C).comp (higherJoinedTensor1552.toLinearMap.comp
    (((TensorProduct.congr (LinearEquiv.funCongrLeft ℂ ℂ ex.symm) (higherRawRight1703 ey)).trans
      rectangularPairTensorEquiv).symm.toLinearMap))

theorem higher_actual_joined_raw_eval1703
    {H I J : Type} [Fintype H] [Fintype I] [DecidableEq (H ⊕ I)]
    {a b E : ℕ} (ex : H ⊕ I ≃ Fin a) (ey : H ⊕ J ≃ Fin b)
    (G : H ⊕ I → (J → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (C : H ⊕ I → (H → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (x : H ⊕ I → ℂ) (u : J → ℂ) (v : H → ℂ) :
    higherActualJoinedRaw1703 ex ey G C
      (radial (LinearEquiv.funCongrLeft ℂ ℂ ex.symm x) (higherRawRight1703 ey (u,v))) =
        higherRowSum G (thirdPureRow x u) + higherRowSum C (thirdPureRow x v) := by
  let e := (TensorProduct.congr (LinearEquiv.funCongrLeft ℂ ℂ ex.symm)
      (higherRawRight1703 ey)).trans rectangularPairTensorEquiv
  have he : e (x ⊗ₜ[ℂ] (u,v)) = radial (LinearEquiv.funCongrLeft ℂ ℂ ex.symm x)
      (higherRawRight1703 ey (u,v)) := by
    simp [e, rectangularPairTensorEquiv_tmul]
  rw [← he]
  change higher_t0_quotient G C (higherJoinedTensor1552 (e.symm (e (x ⊗ₜ[ℂ] (u,v))))) = _
  rw [e.symm_apply_apply,higher_joined_tensor_pure1552]
  rfl

/-- In the single genuine joined quotient the horizontal, vertical and
both views of every crossed cell read the original coordinates. -/
theorem higher_actual_joined_raw_cells1703
    {H I J : Type} [Fintype H] [Fintype I] [DecidableEq (H ⊕ I)]
    [DecidableEq H] [DecidableEq J]
    {a b E : ℕ} (ex : H ⊕ I ≃ Fin a) (ey : H ⊕ J ≃ Fin b)
    (G : H ⊕ I → (J → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (C : H ⊕ I → (H → ℂ) →ₗ[ℂ] (Fin E → ℂ)) :
    higherRetainedFromRaw ex ey (higherActualJoinedRaw1703 ex ey G C) =
      (fun q => match q with
        | .inl (i,j) => G (.inl i) (Pi.single j 1)
        | .inr (.inl (i,j)) => C (.inr i) (Pi.single j 1)
        | .inr (.inr k) => C (.inl k.val.1) (Pi.single k.val.2 1)) := by
  classical
  let X := LinearEquiv.funCongrLeft ℂ ℂ ex.symm
  let Y := higherRawRight1703 ey
  have hx (s : H ⊕ I) : X (Pi.single s 1) = Pi.single (ex s) 1 := by
    funext q
    change (Pi.single s 1 : H ⊕ I → ℂ) (ex.symm q) = _
    simp [Pi.single_apply,Equiv.symm_apply_eq]
  have hy1 (j : J) : Y (Pi.single j 1,0) = Pi.single (ey (.inr j)) 1 := by
    funext q
    obtain ⟨w,rfl⟩ := ey.surjective q
    rcases w with w|w <;> simp [Y,higherRawRight1703,Pi.single_apply]
  have hy2 (j : H) : Y (0,Pi.single j 1) = Pi.single (ey (.inl j)) 1 := by
    funext q
    obtain ⟨w,rfl⟩ := ey.surjective q
    rcases w with w|w <;> simp [Y,higherRawRight1703,Pi.single_apply]
  have hh (s : H ⊕ I) (t : J) :
      higherActualJoinedRaw1703 ex ey G C (radial (Pi.single (ex s) 1)
        (Pi.single (ey (.inr t)) 1)) = G s (Pi.single t 1) := by
    rw [← hx,← hy1]
    rw [higher_actual_joined_raw_eval1703]
    simp [higherRowSum_pure,Pi.single_apply]
  have hv (s : H ⊕ I) (t : H) :
      higherActualJoinedRaw1703 ex ey G C (radial (Pi.single (ex s) 1)
        (Pi.single (ey (.inl t)) 1)) = C s (Pi.single t 1) := by
    rw [← hx,← hy2]
    rw [higher_actual_joined_raw_eval1703]
    simp [higherRowSum_pure,Pi.single_apply]
  funext q
  rcases q with ⟨i,j⟩ | (⟨i,j⟩|k)
  · exact hh (.inl i) j
  · exact hv (.inr i) j
  · exact hv (.inl k.val.1) k.val.2

#print axioms higher_actual_joined_raw_eval1703
#print axioms higher_actual_joined_raw_cells1703
end RectangularH3.LowDeficit
