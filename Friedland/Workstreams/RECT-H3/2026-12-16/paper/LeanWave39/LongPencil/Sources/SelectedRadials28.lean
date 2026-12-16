import MovingJets28
import RadialRank
import FortyEightOwnerGeneric

/-! Derive the selected-radial budget from the genuine generic product
    coordinates, including the case of an empty selection. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b r N : ℕ}

theorem radial_independent28 (h : r ≤ a*b) :
    Contact.Generic (fun z : Marks25 r a b → ℂ => LinearIndependent ℂ (Radial25 z)) := by
  apply (Gale.generic_radial (A := Fin a) (B := Fin b) (R := Fin r) (by simpa using h)).mono
  intro z hz
  let L : (Fin b → Fin a → ℂ) →ₗ[ℂ] (Fin b × Fin a → ℂ) := {
    toFun := fun w i => w i.1 i.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  apply LinearIndependent.of_comp ((dotProductBilin ℂ ℂ).comp L)
  have e : ((dotProductBilin ℂ ℂ).comp L) ∘ Radial25 z =
      fun i => asForm ((Gale.radM.map (eval z)) i) := by
    funext i
    change asForm (L (Radial25 z i)) = _
    apply congrArg asForm
    funext j
    simp [L,Radial25,Gale.radM]
  rw [e]
  rw [Fintype.linearIndependent_iff]
  intro d hd i
  obtain ⟨x,hx⟩ := hz (Pi.single i 1)
  have he : (∑ j, d j • asForm ((Gale.radM.map (eval z)) j)) x = 0 := by rw [hd]; rfl
  rw [LinearMap.sum_apply] at he
  have hv (j : Fin r) : asForm ((Gale.radM.map (eval z)) j) x =
      (Pi.single i (1 : ℂ) : Fin r → ℂ) j := congrFun hx j
  simpa [LinearMap.smul_apply,hv,Pi.single_apply] using he

theorem selected_rank28 (z : Marks25 r a b → ℂ) (hi : LinearIndependent ℂ (Radial25 z))
    (out : Fin N ↪ Fin r) :
    r ≤ N + finrank ℂ (selectedRadials28 out z) := by
  classical
  let U := (Set.range out)ᶜ
  have h : LinearIndependent ℂ (Radial25 z ∘ ((↑) : U → Fin r)) := hi.comp _ Subtype.val_injective
  have he : selectedRadials28 out z =
      Submodule.span ℂ (Set.range (Radial25 z ∘ ((↑) : U → Fin r))) := by
    rw [Set.range_comp,Subtype.range_coe]
    rfl
  rw [he,finrank_span_eq_card h]
  unfold U
  rw [Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin,Fintype.card_fin]
  omega

#print axioms radial_independent28
#print axioms selected_rank28
end
end RectangularH3.FortyEight
