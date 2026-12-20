import OuterNearOwnerBasis

namespace RectangularH3.PaperOuter44.Receiver
open RectangularH3.Packet
noncomputable section
variable {I W : Type} [Fintype I] [Fintype W] {M B Kf : ℕ}

/-- Actual full-owner vector list of the required width B−Kf: the bands
are followed by every coordinate external to the source frame. -/
theorem near_full_owner_installed
    (hM : M≤B) (hK : Kf+Fintype.card W=M)
    (e : NearSites I W ↪ Fin M) (i : I) :
    ∃ (Y : Fin (B-Kf) → Coords B) (f : W ↪ Fin (B-Kf)),
      LinearIndependent ℂ Y ∧
      ∀ w, Y (f w)=standingBand e (Fin.castLEEmb hM) w := by
  classical
  let A := Fin.castLEEmb hM
  let C : Fin (B-M) ↪ Fin B :=
    ⟨fun j => ⟨M+j.val,by have := j.isLt; omega⟩,by
      intro j k h
      apply Fin.ext
      have h' := congrArg Fin.val h
      change M+j.val=M+k.val at h'
      omega⟩
  have hAC : ∀ j k, A j≠C k := by
    intro j k h
    have h' := congrArg Fin.val h
    change j.val=M+k.val at h'
    have := j.isLt
    omega
  have hcard : Fintype.card (W ⊕ Fin (B-M))=Fintype.card (Fin (B-Kf)) := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  let E : (W ⊕ Fin (B-M)) ≃ Fin (B-Kf) := Fintype.equivOfCardEq hcard
  let f : W ↪ Fin (B-Kf) := ⟨fun w => E (.inl w),by
    intro w v h
    exact Sum.inl.inj (E.injective h)⟩
  let Y := literalFullOwner e A C ∘ E.symm
  refine ⟨Y,f,(literal_full_owner_independent e A C hAC i).comp E.symm E.symm.injective,?_⟩
  intro w
  change literalFullOwner e A C (E.symm (E (.inl w)))=_
  rw [E.symm_apply_apply]
  rfl

#print axioms near_full_owner_installed
end
end RectangularH3.PaperOuter44.Receiver
