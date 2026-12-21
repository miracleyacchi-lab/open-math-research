import G29OneTargetZeroBudget
import G29OneTargetZeroOrdinary
import G29OneTargetZeroPackage
import G29OneTargetPhysicalTailRead

namespace RectangularH3.G29OneTarget
open Matrix MvPolynomial
open scoped TensorProduct

private theorem native_single_column0005 (i : Fin 25) (Y : YBank i) (u : CoefI i) :
    columnMap Y (Pi.single u 1) = Y u := by
  classical
  exact columnMap_single_bank i Y u

theorem receiver_zero_package_mem0005
    (s : Fin 23) (Y : ∀ s, YBank (reverseOwner 0 s))
    (hYn : Function.Injective (columnMap (Y s.castSucc)))
    (F : FrameF (NewY 0 s) (OldY 0 s)) (N : FrameN (NewY 0 s) (OldY 0 s))
    (Q : (Fin 47 → ℂ) →ₗ[ℂ] (Fin (47-M (OldY 0 s).val) → ℂ))
    (hQ : Q.ker = Submodule.span ℂ (Set.range (Y s.castSucc)))
    (hFY : ∀ x, Q (columnMap (Y s.succ) x)=F.mulVec x)
    (hK : ∀ x, F.mulVec x=0 ↔ ∃ w, N.mulVec w=x)
    (hFs : ∀ e : Fin (47-M (OldY 0 s).val) ↪ CoefI (NewY 0 s),
      Function.Injective (F.submatrix id e).mulVec)
    (a : CoordG 0) (b : Fin (recv0Add s a)) :
    (nativeStartProjection 0 (columnMap (Y s.succ) (recv0NativePackage s N a b))) ⊗ₜ[ℂ]
      (Pi.single a 1 : CoordG 0 → ℂ) ∈
      LinearMap.range (recv0ProjectedMap (recv0RawSeed (receiverZeroBanks Y))) := by
  classical
  let i := NewY 0 s
  let YY := receiverZeroBanks Y
  let t := recv0RawSeed YY
  have hb (u : CoefI i) : YY i u = Y s.succ u := congrFun (receiverZeroBanks_at_stage Y s.succ) u
  have hf (u : Fin (recv0Fill i.val a.val).length) :
      nativeStartProjection 0 (Y s.succ (recv0FillEmbed i a u)) ⊗ₜ[ℂ]
        (Pi.single a 1 : CoordG 0 → ℂ) ∈ LinearMap.range (recv0ProjectedMap t) := by
    rw [←hb]
    exact receiver_zero_ordinary0005 YY i _ a (recv0RawSeed_z_filler0005 YY i a u)
  have ho (u : CoefI i) (hu : recv0ReserveLabel i a=some u) :
      nativeStartProjection 0 (Y s.succ u) ⊗ₜ[ℂ]
        (Pi.single a 1 : CoordG 0 → ℂ) ∈ LinearMap.range (recv0ProjectedMap t) := by
    rw [←hb]
    exact receiver_zero_ordinary0005 YY i u a (recv0RawSeed_z_reserve0005 YY i a u hu)
  have hk (u : CoefI i) (hu : recv0ReserveLabel i a=some u) (j : KernelD i (OldY 0 s)) :
      nativeStartProjection 0 (columnMap (Y s.succ) (donorCutCoef0005 i u (N.col j))) ⊗ₜ[ℂ]
        (Pi.single a 1 : CoordG 0 → ℂ) ∈ LinearMap.range (recv0ProjectedMap t) := by
    obtain ⟨w,hw⟩ := recv0ReserveLabel_actual i a u hu
    exact g29_zero_tail_stage_mem0005 s i rfl Y t (recv0RawSeed_y0005 YY)
      (nativeStartProjection 0) (zPlaceProjection 0) hYn F N Q hQ hFY hK hFs
      u (actual_reserved_group (g:=0) i u a.val w hw).1 a
      (recv0RawSeed_z_reserve0005 YY i a u hu) j
  have H (r : Option (CoefI i)) (hr : recv0ReserveLabel i a=r) (j : Recv0Index s a r) :
      nativeStartProjection 0 (columnMap (Y s.succ) (recv0CoeffByIndex s a N r j)) ⊗ₜ[ℂ]
        (Pi.single a 1 : CoordG 0 → ℂ) ∈ LinearMap.range (recv0ProjectedMap t) := by
    cases r with
    | none => simpa only [recv0CoeffByIndex,native_single_column0005] using hf j
    | some u =>
      change ((Unit ⊕ KernelD i (OldY 0 s)) ⊕ Fin (recv0Fill i.val a.val).length) at j
      rcases j with (⟨⟩ | k) | j
      · simp only [recv0CoeffByIndex,reserveAndFillCoeffs,Sum.elim_inl]
        rw [native_single_column0005 i (Y s.succ) u]
        exact ho u hr
      · have he : recv0CoeffByIndex s a N (.some u) (.inl (.inr k)) =
            donorCutCoef0005 i u (N.col k) := by
          funext w
          simp [recv0CoeffByIndex,reserveAndFillCoeffs,donorCutCoef0005,and_comm] <;> rfl
        rw [he]
        exact hk u hr k
      · simp only [recv0CoeffByIndex,reserveAndFillCoeffs,Sum.elim_inr]
        rw [native_single_column0005 i (Y s.succ) (recv0FillEmbed i a j)]
        exact hf j
  exact H _ rfl ((recv0IndexEquiv s a).symm b)

#print axioms receiver_zero_package_mem0005
end RectangularH3.G29OneTarget
