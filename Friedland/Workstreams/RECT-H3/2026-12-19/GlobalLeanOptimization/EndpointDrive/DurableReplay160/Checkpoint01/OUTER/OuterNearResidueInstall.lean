import OuterNearResidueOwners

namespace RectangularH3.PaperOuter44.Receiver
noncomputable section
variable {W : Type} [Fintype W] {M B Kf : ℕ}

def nearResidueExtend (β : Fin M ⊕ Fin (B-M) ≃ Fin B) (v : Fin M → ℂ) :
    Fin B → ℂ := Sum.elim v (fun _ => 0) ∘ β.symm

theorem near_residue_owner_eval (β : Fin M ⊕ Fin (B-M) ≃ Fin B)
    (v : Fin M → ℂ) (j : Fin M) : nearResidueExtend β v (β (.inl j)) = v j := by
  simp [nearResidueExtend]

/-- The common zero-sum residue rows themselves become the first kind
of full-owner rows. Exterior coordinate axes give the remaining rows;
no separate standing-band specialization is used. -/
theorem near_install_residue_owners
    (hM : M≤B) (hK : Kf+Fintype.card W=M)
    (w : W → Fin M → ℂ) (hw : LinearIndependent ℂ w) :
    ∃ (β : Fin M ⊕ Fin (B-M) ≃ Fin B)
      (Y : Fin (B-Kf) → Fin B → ℂ) (p : W ↪ Fin (B-Kf)),
      LinearIndependent ℂ Y ∧
      (∀ u, Y (p u)=nearResidueExtend β (w u)) := by
  classical
  have hβ : Fintype.card (Fin M ⊕ Fin (B-M))=Fintype.card (Fin B) := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  let β := Fintype.equivOfCardEq hβ
  let A : W ⊕ Fin (B-M) → Fin B → ℂ :=
    Sum.elim (fun u => nearResidueExtend β (w u))
      (fun j k => if k=β (.inr j) then 1 else 0)
  have hA : LinearIndependent ℂ A := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have hi : ∑ u : W,c (.inl u) • w u=0 := by
      funext k
      have hh := congrFun hc (β (.inl k))
      simpa [A,Fintype.sum_sum_type,nearResidueExtend,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul] using hh
    cases q with
    | inl u => exact Fintype.linearIndependent_iff.mp hw _ hi u
    | inr j =>
      have hh := congrFun hc (β (.inr j))
      simpa [A,Fintype.sum_sum_type,nearResidueExtend,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul,β.injective.eq_iff,eq_comm] using hh
  have hc : Fintype.card (W ⊕ Fin (B-M))=Fintype.card (Fin (B-Kf)) := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  let E := Fintype.equivOfCardEq hc
  let p : W ↪ Fin (B-Kf) := ⟨fun u => E (.inl u),fun _ _ h => Sum.inl.inj (E.injective h)⟩
  refine ⟨β,A ∘ E.symm,p,hA.comp E.symm E.symm.injective,?_⟩
  intro u
  change A (E.symm (E (.inl u))) = _
  rw [E.symm_apply_apply]
  rfl

#print axioms near_install_residue_owners
end
end RectangularH3.PaperOuter44.Receiver
