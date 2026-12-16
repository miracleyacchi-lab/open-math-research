import PencilSteinerHead

namespace RectangularH3.ShortPencil.Steiner
open Finset
noncomputable section

variable {t : ℕ}

theorem triangle (s : Finset (Fin t)) (h : s.card=3)
    {x y : Fin t} (hxy : x≠y) (hx : x∈s) (hy : y∈s) :
    ∃ z, s={x,y,z} ∧ x≠z ∧ y≠z := by
  have hy' : y∈s.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
  have he : ((s.erase x).erase y).card=1 := by
    rw [card_erase_of_mem hy',card_erase_of_mem hx,h]
  obtain ⟨z,hz⟩ := card_eq_one.mp he
  have hz' : z∈(s.erase x).erase y := by rw [hz]; simp
  have hxz := (mem_erase.mp (mem_erase.mp hz').2).1.symm
  have hyz := (mem_erase.mp hz').1.symm
  refine ⟨z,?_,hxz,hyz⟩
  rw [← hz,insert_erase hy',insert_erase hx]

theorem triangle_count (B : Finset (Finset (Fin t)))
    (h₃ : ∀ s∈B, s.card=3)
    (hcover : ∀ x y : Fin t, x≠y → ∃! s : ↑B, x∈s.val ∧ y∈s.val) :
    3*(2*B.card)=t*(t-1) := by
  have hunion : B.biUnion Finset.offDiag = (univ : Finset (Fin t)).offDiag := by
    ext ⟨x,y⟩
    simp only [mem_biUnion,mem_offDiag,mem_univ,true_and]
    constructor
    · rintro ⟨s,_,_,_,h⟩; exact h
    · intro h
      obtain ⟨s,hs,_⟩ := hcover _ _ h
      exact ⟨s.val,s.property,hs.1,hs.2,h⟩
  have hd : (B : Set (Finset (Fin t))).PairwiseDisjoint Finset.offDiag := by
    intro s hs u hu hne
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    obtain ⟨a,b,hxy⟩ := mem_offDiag.mp hx
    obtain ⟨c,d,_⟩ := mem_offDiag.mp hy
    obtain ⟨v,_,hun⟩ := hcover x y hxy
    exact hne (congrArg Subtype.val ((hun ⟨s,hs⟩ ⟨a,b⟩).trans (hun ⟨u,hu⟩ ⟨c,d⟩).symm))
  calc
    _ = ∑ s∈B, s.offDiag.card := by
      rw [sum_congr rfl (fun s hs => show s.offDiag.card = 6 by rw [offDiag_card,h₃ s hs])]
      simp [Nat.mul_comm,Nat.mul_assoc]
    _ = (B.biUnion Finset.offDiag).card := (card_biUnion hd).symm
    _ = _ := by rw [hunion,offDiag_card,Finset.card_univ,Fintype.card_fin, Nat.mul_sub_left_distrib, Nat.mul_one]

/-- A genuine Steiner triple system supplies both the cover and its exact
label count; no external tabulation or unverified budget premise. -/
def Design.ofSteiner (B : Finset (Finset (Fin t)))
    (h₃ : ∀ s∈B, s.card=3)
    (hcover : ∀ x y : Fin t, x≠y → ∃! s : ↑B, x∈s.val ∧ y∈s.val) : Design t B.card := by
  let E : (↑B : Type) ≃ Fin B.card := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun i => (E.symm i).val, ?_, triangle_count B h₃ hcover⟩
  intro x y hi
  obtain ⟨s,hs,_⟩ := hcover _ _ hi
  obtain ⟨z,hz,hxz,hyz⟩ := triangle s.val (h₃ _ s.property) hi hs.1 hs.2
  exact ⟨E s,z,by simpa only [E.symm_apply_apply] using hz,hxz,hyz⟩

#print axioms Design.ofSteiner
end
end RectangularH3.ShortPencil.Steiner
