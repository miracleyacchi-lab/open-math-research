import CoreFanLiteralContactEmbedded476
import CoreFanFullCanonicalUpper449

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module LinearMap RectangularH3.Contact
noncomputable section

theorem full_marked_contact_rank477 {a b c r : ℕ}
    (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (S : Submodule ℂ (Fin a × Fin b → ℂ)) (hT : T.rank = c)
    (hS : ∀ i, contactImageLabel449 m T i ≤ S)
    (hLocal : ∀ w ∈ ker (literalJac293 m).transpose.mulVecLin, ∀ i,
      literalPairMatrix362 m i *ᵥ literalPairVelocity465 w i ∈ contactImageLabel449 m T i)
    (hInd : LinearIndependent ℂ (literalRadial302 (literalMarkPack294 m)))
    (hR : ∀ i, rawRadialSpan313 (literalMarkPack294 m) ⊓
        range (literalPairMatrix362 m i).mulVecLin =
      Submodule.span ℂ {literalRadial302 (literalMarkPack294 m) i}) :
    let R := rawRadialSpan313 (literalMarkPack294 m)
    let B := actualContactPlane449 m T S R
    finrank ℂ (labelledContactTensor403
      (fun i => Submodule.span ℂ {T.mulVecLin.rangeRestrict (m.z i)}) B) +
      r*(a+b+c) = (∑ i, finrank ℂ (B i)) + 2*r + (literalJac293 m).rank := by
  dsimp only
  let R := rawRadialSpan313 (literalMarkPack294 m)
  let B := actualContactPlane449 m T S R
  have hI : Function.Injective T.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h := T.mulVecLin.finrank_range_add_finrank_ker
    change T.rank + finrank ℂ (ker T.mulVecLin) = finrank ℂ (Fin c → ℂ) at h
    rw [hT,Module.finrank_pi,Fintype.card_fin] at h
    omega
  let e := LinearEquiv.ofInjective T.mulVecLin hI
  let E : S.map R.mkQ →ₗ[ℂ] LiteralContactQ474 m := (S.map R.mkQ).subtype
  have hLift (i) (v : B i) : ∃ η : PairArm300 a b → ℂ,
      R.mkQ (literalPairMatrix362 m i *ᵥ η)=E v := by
    obtain ⟨w,⟨⟨η,τ⟩,_,hw⟩,he⟩ := v.property
    exact ⟨η,by rw [show literalPairMatrix362 m i *ᵥ η=w from hw]; exact he⟩
  have hLoc (w) (hw : w ∈ ker (literalJac293 m).transpose.mulVecLin) (i) :
      ∃ v : B i, literalPairProjection465 m w i=E v := by
    let y := literalPairMatrix362 m i *ᵥ literalPairVelocity465 w i
    have hy : y ∈ contactImageLabel449 m T i := hLocal w hw i
    let v : S.map R.mkQ := ⟨R.mkQ y,Submodule.mem_map_of_mem (hS i hy)⟩
    have hv : v ∈ B i := ⟨y,hy,rfl⟩
    exact ⟨⟨v,hv⟩,literal_pair_projection_eval473 m w i⟩
  have h := literal_embedded_contact_rank476 m e E Subtype.val_injective B hLift hLoc hInd hR
  exact h

#print axioms full_marked_contact_rank477
end
end RectangularH3.FortyEight.SmallWide
