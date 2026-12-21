import D8BlockRoster2232
import D8DirectSubset2232
import D8Actual57_2232
import GaleBlocks
import PaperGaleCompleteRows1920

namespace RectangularH3.D8Representative
open Gale Nodal D8Arm1552 D8Coordinate1522
noncomputable section

def stencilAt2232 (i : Σ t, J2232 t) (u : Σ t, S2232 t) : ℂ :=
  if h : u.1 = i.1 then
    stencil2232 i.1 i.2 (h ▸ u.2)
  else 0

def blockMatrix2232 (i : Σ t, J2232 t) (p : Fin 437) : ℂ :=
  stencilAt2232 i (slotEq2232.symm p)

private theorem slot_mk_eq2232 (v : Σ t, S2232 t) {t : T2232} (h : v.1 = t) :
    (⟨t,h ▸ v.2⟩ : Σ s, S2232 s) = v := by
  cases v
  cases h
  rfl

theorem block_local2232 (t : T2232) :
    ∃ x : Fin 437 → Fin 13 → ℂ, ∃ y : Fin 437 → Fin 38 → ℂ,
      GaleDirect (slots2232 t) (stencil2232 t) x y := by
  rcases t with t|t
  · obtain ⟨e,x,y,h⟩ := actual_gale_57_2232
    exact move_witness2232 e (slots2232 (.inl t)) _ x y h
  · have ht : widths2232 t ≤ 7 := by
      unfold widths2232
      split <;> omega
    let e := (Fintype.equivOfCardEq (by simp) : Fin 7 ≃ Fin 6 ⊕ Unit)
    let j : Fin (widths2232 t) ↪ Fin 6 ⊕ Unit :=
      ⟨fun i => e (Fin.castLE ht i), fun _ _ h => Fin.ext (congrArg (fun v : Fin 7 => v.val) (e.injective h))⟩
    let p : Fin (widths2232 t) ↪ Fin 437 :=
      j.trans ((d8LocalPrivate2232 0).trans initialPhysical2232)
    have hd := linked_owner_direct2018 _ _ _ linked_actual_15_2123 (0 : Fin 8)
    have hp : Direct p (fun i a => (actualX i a : ℂ)) (fun i b => (actualY i b : ℂ)) := by
      have he : ((rawMark ∘ linkedPos1920) ∘ fun k : Fin (widths2232 t) =>
          (.inr ((0 : Fin 8), j k) : LinkedIndex1920)) = p := by
        funext k
        change (rawMark ∘ linkedPos1920) (.inr ((0 : Fin 8),j k)) =
          (initialPhysical2232 ∘ d8Slots2018) (.inr ((0 : Fin 8),j k))
        rw [initial_slots2232]
      rw [← he]
      exact direct_subset2232 hd j
    exact move_witness2232 p (slots2232 (.inr t)) _ _ _ (single_gale_of_direct2232 hp)

theorem grid_13_38_375_paper2232 : GridSpan 13 38 375 437 := by
  have hh (t : T2232) (j : J2232 t) (u : S2232 t) :
      blockMatrix2232 ⟨t,j⟩ (slots2232 t u) = stencil2232 t j u := by
    change stencilAt2232 ⟨t,j⟩ (slotEq2232.symm (slotEq2232 ⟨t,u⟩)) = _
    rw [Equiv.symm_apply_apply]
    exact dif_pos rfl
  have hz (t : T2232) (j : J2232 t) (p : Fin 437)
      (hp : p ∉ Set.range (slots2232 t)) : blockMatrix2232 ⟨t,j⟩ p = 0 := by
    apply dif_neg
    intro he
    change (slotEq2232.symm p).1 = t at he
    apply hp
    refine ⟨he ▸ (slotEq2232.symm p).2, ?_⟩
    change slotEq2232 ⟨t,he ▸ (slotEq2232.symm p).2⟩ = p
    rw [slot_mk_eq2232 _ he, Equiv.apply_symm_apply]
  have hc (p : Fin 437) : ∃ t, p ∈ Set.range (slots2232 t) := by
    obtain ⟨⟨t,u⟩,hu⟩ := slotEq2232.surjective p
    exact ⟨t,u,hu⟩
  obtain ⟨x,y,hxy⟩ := common_gale_blocks slots2232 stencil2232 blockMatrix2232
    block_local2232 hh hz hc
  let Γ : Matrix (Fin 62) (Fin 437) ℂ := fun i p => blockMatrix2232 (rowEq2232.symm i) p
  refine grid_of_gale1920 (h := 62) (by decide) x y Γ ?_
  intro F hF hsum
  apply hxy F hF
  intro i b a
  simpa only [Γ, Equiv.symm_apply_apply] using hsum (rowEq2232 i) b a

#print axioms grid_13_38_375_paper2232
end
end RectangularH3.D8Representative
