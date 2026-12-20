import OuterNearFullOwnerInstall

namespace RectangularH3.PaperOuter44.Receiver
open RectangularH3.Packet
noncomputable section
variable {I W : Type} [Fintype I] [Fintype W] {M B Kf R : ℕ}

/-- Install the donor's axis list and the actual full destination's independent
standing owner list into one physical R-mark middle-factor array. Neither
block is modeled as a separate raw chart. -/
theorem near_install_literal_roster
    (e : NearSites I W ↪ Fin M) (i : I) (hM : M≤B)
    (hK : Kf+Fintype.card W=M)
    (src : Fin M ↪ Fin R) (full : Fin (B-Kf) ↪ Fin R)
    (hdisj : ∀ j k, src j ≠ full k) :
    ∃ (y : ListOf R B) (p : W ↪ Fin (B-Kf)),
      (∀ j, y (src j)=axis (Fin.castLEEmb hM j)) ∧
      LinearIndependent ℂ (y ∘ full) ∧
      (∀ w, y (full (p w))=standingBand e (Fin.castLEEmb hM) w) := by
  obtain ⟨Y,p,hY,hp⟩ := near_full_owner_installed hM hK e i
  let loc : Fin M ⊕ Fin (B-Kf) → Fin R := Sum.elim src full
  have hinj : Function.Injective loc := by
    rintro (j|j) (k|k) h
    · exact congrArg Sum.inl (src.injective h)
    · exact (hdisj j k h).elim
    · exact (hdisj k j h.symm).elim
    · exact congrArg Sum.inr (full.injective h)
  let fac : Fin M ⊕ Fin (B-Kf) → Coords B :=
    Sum.elim (fun j => axis (Fin.castLEEmb hM j)) Y
  let y : ListOf R B := Function.extend loc fac 0
  have hsrc (j : Fin M) : y (src j)=axis (Fin.castLEEmb hM j) :=
    hinj.extend_apply fac 0 (.inl j)
  have hfull : y ∘ full = Y := funext fun j => hinj.extend_apply fac 0 (.inr j)
  refine ⟨y,p,hsrc,by simpa only [hfull] using hY,fun w => ?_⟩
  exact (congrFun hfull (p w)).trans (hp w)

#print axioms near_install_literal_roster
end
end RectangularH3.PaperOuter44.Receiver
