import CyclicAllLocalOrdinary0134
import CyclicAllPackage0134
import CyclicAllLocalTail0134

namespace RectangularH3.G29OneTarget
open Matrix MvPolynomial
open scoped TensorProduct

variable {g : Fin 25} (data : ActualReceiverData0134 g)

private theorem native_single_column0005 (i : Fin 25) (Y : YBank i) (u : CoefI i) :
    columnMap Y (Pi.single u 1) = Y u := by
  classical
  exact columnMap_single_bank i Y u

theorem receiver_package_mem0134
    (s : Fin 23) (Y : ∀ s, YBank (reverseOwner g s))
    (hYn : Function.Injective (columnMap (Y s.castSucc)))
    (F : FrameF (NewY g s) (OldY g s)) (N : FrameN (NewY g s) (OldY g s))
    (Q : (Fin 47 → ℂ) →ₗ[ℂ] (Fin (47-M (OldY g s).val) → ℂ))
    (hQ : Q.ker = Submodule.span ℂ (Set.range (Y s.castSucc)))
    (hFY : ∀ x, Q (columnMap (Y s.succ) x)=F.mulVec x)
    (hK : ∀ x, F.mulVec x=0 ↔ ∃ w, N.mulVec w=x)
    (hFs : ∀ e : Fin (47-M (OldY g s).val) ↪ CoefI (NewY g s),
      Function.Injective (F.submatrix id e).mulVec)
    (a : CoordG g) (b : Fin (recvAdd0134 data s a)) :
    (nativeStartProjection g (columnMap (Y s.succ) (recvNativePackage0134 data s N a b))) ⊗ₜ[ℂ]
      (Pi.single a 1 : CoordG g → ℂ) ∈
      LinearMap.range (recvProjectedMap0134 g (recvRawSeed0134 data (receiverBanks0134 g Y))) := by
  classical
  let i := NewY g s
  let YY := receiverBanks0134 g Y
  let t := recvRawSeed0134 data YY
  have hb (u : CoefI i) : YY i u = Y s.succ u := congrFun (receiverBanks_at_stage0134 g Y s.succ) u
  have hf (u : Fin (recvFill0134 data i.val a.val).length) :
      nativeStartProjection g (Y s.succ (recvFillEmbed0134 data i a u)) ⊗ₜ[ℂ]
        (Pi.single a 1 : CoordG g → ℂ) ∈ LinearMap.range (recvProjectedMap0134 g t) := by
    rw [←hb]
    exact receiver_ordinary_mem0134 data YY i _ a (recvRawSeed_z_filler0134 data YY i a u)
  have ho (u : CoefI i) (hu : recvReserveLabel0134 data i a=some u) :
      nativeStartProjection g (Y s.succ u) ⊗ₜ[ℂ]
        (Pi.single a 1 : CoordG g → ℂ) ∈ LinearMap.range (recvProjectedMap0134 g t) := by
    rw [←hb]
    exact receiver_ordinary_mem0134 data YY i u a (recvRawSeed_z_reserve0134 data YY i a u hu)
  have hk (u : CoefI i) (hu : recvReserveLabel0134 data i a=some u) (j : KernelD i (OldY g s)) :
      nativeStartProjection g (columnMap (Y s.succ) (donorCutCoef0005 i u (N.col j))) ⊗ₜ[ℂ]
        (Pi.single a 1 : CoordG g → ℂ) ∈ LinearMap.range (recvProjectedMap0134 g t) := by
    obtain ⟨w,hw⟩ := recvReserveLabel_actual0134 data i a u hu
    exact receiver_tail_stage_mem0134 g s i rfl Y t (recvRawSeed_y0134 data YY)
      (nativeStartProjection g) (zPlaceProjection g) hYn F N Q hQ hFY hK hFs
      u (actual_reserved_group (g:=g) i u a.val w hw).1 a
      (recvRawSeed_z_reserve0134 data YY i a u hu) j
  have H (r : Option (CoefI i)) (hr : recvReserveLabel0134 data i a=r) (j : RecvIndex0134 data s a r) :
      nativeStartProjection g (columnMap (Y s.succ) (recvCoeffByIndex0134 data s a N r j)) ⊗ₜ[ℂ]
        (Pi.single a 1 : CoordG g → ℂ) ∈ LinearMap.range (recvProjectedMap0134 g t) := by
    cases r with
    | none => simpa only [recvCoeffByIndex0134,native_single_column0005] using hf j
    | some u =>
      change ((Unit ⊕ KernelD i (OldY g s)) ⊕ Fin (recvFill0134 data i.val a.val).length) at j
      rcases j with (e | k) | j
      · have he : recvCoeffByIndex0134 data s a N (.some u) (.inl (.inl e)) =
            (Pi.single u (1 : ℂ) : CoefI (NewY g s) → ℂ) := by
          funext w
          by_cases hw : w = u
          · simp [recvCoeffByIndex0134,reserveAndFillCoeffs,hw]
          · simp [recvCoeffByIndex0134,reserveAndFillCoeffs,hw]
        rw [he, native_single_column0005 (NewY g s) (Y s.succ) u]
        exact ho u hr
      · have he : recvCoeffByIndex0134 data s a N (.some u) (.inl (.inr k)) =
            donorCutCoef0005 i u (N.col k) := by
          funext w
          simp [recvCoeffByIndex0134,reserveAndFillCoeffs,donorCutCoef0005,and_comm,i]
        rw [he]
        exact hk u hr k
      · let uF : CoefI (NewY g s) := recvFillEmbed0134 data (NewY g s) a j
        have he : recvCoeffByIndex0134 data s a N (.some u) (.inr j) =
            (Pi.single uF (1 : ℂ) : CoefI (NewY g s) → ℂ) := by
          funext w
          by_cases hw : w = uF
          · simp [recvCoeffByIndex0134,reserveAndFillCoeffs,← show uF = recvFillEmbed0134 data (NewY g s) a j from rfl,hw]
          · simp [recvCoeffByIndex0134,reserveAndFillCoeffs,← show uF = recvFillEmbed0134 data (NewY g s) a j from rfl,hw]
        rw [he, native_single_column0005 (NewY g s) (Y s.succ) uF]
        exact hf j
  exact H _ rfl ((recvIndexEquiv0134 data s a).symm b)

#print axioms receiver_package_mem0134
end RectangularH3.G29OneTarget
