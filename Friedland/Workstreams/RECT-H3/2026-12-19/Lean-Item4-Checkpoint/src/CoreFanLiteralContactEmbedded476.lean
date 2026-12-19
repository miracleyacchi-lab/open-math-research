import CoreFanLiteralContactRange474

namespace RectangularH3.FortyEight.SmallWide
open Matrix Module LinearMap
noncomputable section

variable {a b c r : ℕ} (m : Mark293 a b c r)
variable {P S : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup S] [Module ℂ S]

/-- Tensor contact may be expressed in its native support and coefficient
spaces; a support embedding does not require arbitrary lifts outside it. -/
theorem literal_embedded_contact_rank476 [FiniteDimensional ℂ S]
    (e : (Fin c → ℂ) ≃ₗ[ℂ] P) (E : S →ₗ[ℂ] LiteralContactQ474 m)
    (hE : Function.Injective E) (B : Fin r → Submodule ℂ S)
    (hLift : ∀ i (v : B i), ∃ η : PairArm300 a b → ℂ,
      (rawRadialSpan313 (literalMarkPack294 m)).mkQ (literalPairMatrix362 m i *ᵥ η)=E v)
    (hLocal : ∀ w ∈ ker (literalJac293 m).transpose.mulVecLin, ∀ i,
      ∃ v : B i, literalPairProjection465 m w i=E v)
    (hInd : LinearIndependent ℂ (literalRadial302 (literalMarkPack294 m)))
    (hR : ∀ i, rawRadialSpan313 (literalMarkPack294 m) ⊓
        range (literalPairMatrix362 m i).mulVecLin =
      Submodule.span ℂ {literalRadial302 (literalMarkPack294 m) i}) :
    finrank ℂ (labelledContactTensor403 (fun i => Submodule.span ℂ {e (m.z i)}) B) +
      r*(a+b+c) = (∑ i, finrank ℂ (B i)) + 2*r + (literalJac293 m).rank := by
  classical
  let D := (i : Fin r) → B i
  let B' : Fin r → Submodule ℂ (LiteralContactQ474 m) := fun _ => ⊤
  let F : D →ₗ[ℂ] (Fin r → LiteralContactQ474 m) :=
    LinearMap.pi fun i => (E.comp (B i).subtype).comp (LinearMap.proj i)
  let K := ker (markedContactSum456 m.z B)
  let L := ker (literalJac293 m).transpose.mulVecLin
  have hF : Function.Injective F := by
    intro u v hu
    exact funext (fun i => Subtype.ext (hE (congrFun hu i)))
  have hk (u : D) : u ∈ K ↔ ∃ w ∈ L, ∀ i, literalPairProjection465 m w i=E (u i) := by
    let u' : (i : Fin r) → B' i := fun i => ⟨E (u i),Submodule.mem_top⟩
    have h := literal_contact_relation473 m B' u' (fun i => hLift i (u i))
    change u ∈ ker (markedContactSum456 m.z B) ↔ _
    rw [marked_contact_slices472] at h ⊢
    rw [← h]
    constructor
    · intro hu i
      change (∑ j, m.z j i • E (u j : S))=0
      simpa only [map_sum,map_smul,map_zero] using congrArg E (hu i)
    · intro hu i
      apply hE
      simpa only [map_sum,map_smul,map_zero] using hu i
  have hMap : range (F.comp K.subtype) = range ((literalPairProjection465 m).domRestrict L) := by
    ext y
    constructor
    · rintro ⟨⟨u,hu⟩,rfl⟩
      obtain ⟨w,hw,h⟩ := (hk u).mp hu
      exact ⟨⟨w,hw⟩,funext h⟩
    · rintro ⟨⟨w,hw⟩,rfl⟩
      choose v hv using hLocal w hw
      exact ⟨⟨v,(hk v).mpr ⟨w,hw,hv⟩⟩,(funext hv).symm⟩
  have hFin : finrank ℂ K = finrank ℂ (range ((literalPairProjection465 m).domRestrict L)) :=
    (LinearMap.finrank_range_of_inj (f := F.comp K.subtype) (hF.comp Subtype.val_injective)).symm.trans
      (congrArg (fun p : Submodule ℂ (Fin r → LiteralContactQ474 m) => finrank ℂ p) hMap)
  have hNum := literal_left_projection_excess470 m hInd hR
  dsimp only at hNum
  have hN := marked_contact_rank_nullity456 (e ∘ m.z) B
  rw [marked_contact_change_axis456 e m.z B,show ker (markedContactSum456 m.z B)=K from rfl,hFin] at hN
  change finrank ℂ (labelledContactTensor403 (fun i => Submodule.span ℂ {e (m.z i)}) B) + _ = _ at hN
  change finrank ℂ (range ((literalPairProjection465 m).domRestrict L)) + 2*r + (literalJac293 m).rank = _ at hNum
  omega

#print axioms literal_embedded_contact_rank476
end
end RectangularH3.FortyEight.SmallWide
