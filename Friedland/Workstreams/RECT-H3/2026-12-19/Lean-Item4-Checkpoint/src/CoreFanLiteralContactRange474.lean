import CoreFanLiteralContactRelation473
import CoreFanLiteralGaugeExcess470

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module LinearMap
open scoped TensorProduct
noncomputable section

variable {a b c r : ℕ} (m : Mark293 a b c r)
abbrev LiteralContactQ474 := ((Fin a × Fin b → ℂ) ⧸ rawRadialSpan313 (literalMarkPack294 m))
def literalContactTuple474 (B : Fin r → Submodule ℂ (LiteralContactQ474 m)) :
    ((i : Fin r) → B i) →ₗ[ℂ] (Fin r → LiteralContactQ474 m) :=
  LinearMap.pi fun i => (B i).subtype.comp (LinearMap.proj i)

theorem literal_contact_range474
    (B : Fin r → Submodule ℂ (LiteralContactQ474 m))
    (hLift : ∀ i (v : B i), ∃ η : PairArm300 a b → ℂ,
      (rawRadialSpan313 (literalMarkPack294 m)).mkQ (literalPairMatrix362 m i *ᵥ η)=v)
    (hLocal : ∀ w ∈ ker (literalJac293 m).transpose.mulVecLin, ∀ i,
      literalPairProjection465 m w i ∈ B i) :
    (ker (markedContactSum456 m.z B)).map (literalContactTuple474 m B) =
      range ((literalPairProjection465 m).domRestrict (ker (literalJac293 m).transpose.mulVecLin)) := by
  apply Submodule.ext
  intro v
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨w,hw,he⟩ := (literal_contact_relation473 m B u (fun i => hLift i (u i))).mp hu
    exact ⟨⟨w,hw⟩,funext he⟩
  · rintro ⟨⟨w,hw⟩,rfl⟩
    let u : (i : Fin r) → B i := fun i => ⟨literalPairProjection465 m w i,hLocal w hw i⟩
    exact ⟨u,(literal_contact_relation473 m B u (fun i => hLift i (u i))).mpr
      ⟨w,hw,fun _ => rfl⟩,rfl⟩

theorem literal_contact_kernel_rank474
    (B : Fin r → Submodule ℂ (LiteralContactQ474 m))
    (hLift : ∀ i (v : B i), ∃ η : PairArm300 a b → ℂ,
      (rawRadialSpan313 (literalMarkPack294 m)).mkQ (literalPairMatrix362 m i *ᵥ η)=v)
    (hLocal : ∀ w ∈ ker (literalJac293 m).transpose.mulVecLin, ∀ i,
      literalPairProjection465 m w i ∈ B i)
    (hInd : LinearIndependent ℂ (literalRadial302 (literalMarkPack294 m)))
    (hR : ∀ i, rawRadialSpan313 (literalMarkPack294 m) ⊓
        range (literalPairMatrix362 m i).mulVecLin =
      Submodule.span ℂ {literalRadial302 (literalMarkPack294 m) i}) :
    finrank ℂ (ker (markedContactSum456 m.z B)) + 2*r + (literalJac293 m).rank =
      r*(a+b+c) := by
  have hi : Function.Injective (literalContactTuple474 m B) := by
    intro u v h
    exact funext (fun i => Subtype.ext (congrFun h i))
  have h := literal_left_projection_excess470 m hInd hR
  dsimp only at h
  rw [← literal_contact_range474 m B hLift hLocal] at h
  let K := ker (markedContactSum456 m.z B)
  have hK : finrank ℂ (K.map (literalContactTuple474 m B)) = finrank ℂ K := by
    have he : range ((literalContactTuple474 m B).comp K.subtype) =
        K.map (literalContactTuple474 m B) := by rw [LinearMap.range_comp,Submodule.range_subtype]
    rw [← he]
    exact LinearMap.finrank_range_of_inj (hi.comp Subtype.val_injective)
  rw [hK] at h
  exact h

theorem literal_marked_contact_tensor_rank474
    (B : Fin r → Submodule ℂ (LiteralContactQ474 m))
    (hLift : ∀ i (v : B i), ∃ η : PairArm300 a b → ℂ,
      (rawRadialSpan313 (literalMarkPack294 m)).mkQ (literalPairMatrix362 m i *ᵥ η)=v)
    (hLocal : ∀ w ∈ ker (literalJac293 m).transpose.mulVecLin, ∀ i,
      literalPairProjection465 m w i ∈ B i)
    (hInd : LinearIndependent ℂ (literalRadial302 (literalMarkPack294 m)))
    (hR : ∀ i, rawRadialSpan313 (literalMarkPack294 m) ⊓
        range (literalPairMatrix362 m i).mulVecLin =
      Submodule.span ℂ {literalRadial302 (literalMarkPack294 m) i}) :
    finrank ℂ (labelledContactTensor403 (fun i => Submodule.span ℂ {m.z i}) B) +
      r*(a+b+c) = (∑ i, finrank ℂ (B i)) + 2*r + (literalJac293 m).rank := by
  have h := literal_contact_kernel_rank474 m B hLift hLocal hInd hR
  have h₀ := marked_contact_rank_nullity456 m.z B
  omega

#print axioms literal_marked_contact_tensor_rank474
#print axioms literal_contact_range474
#print axioms literal_contact_kernel_rank474
end
end RectangularH3.FortyEight.SmallWide
