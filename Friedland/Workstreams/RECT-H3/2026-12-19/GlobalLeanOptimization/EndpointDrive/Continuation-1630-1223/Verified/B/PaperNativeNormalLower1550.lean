import PaperSupportNormalRead1520

namespace RectangularH3.PaperPencil
open Module Matrix LinearMap Polynomial MvPolynomial RectangularH3.SharedSpine
noncomputable section

variable {E I O H : Type}
variable [Fintype E] [Fintype I] [Fintype O] [Fintype H]

theorem paper_native_normal_lower1550
    (K : I→Submodule ℂ (E→ℂ)) (Γ : Matrix O I ℂ) (F : ∀i,K i)
    (P : Submodule ℂ (E→ℂ))
    (hspan : LinearMap.range (paperSupport1405 K F)=P)
    (hF : paperGammaMap1405 K Γ F=0)
    (hMax : ∀ Γ' : Matrix O I ℂ, finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ'))≤
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)))
    (hSupportMax : ∀ (Γ' : Matrix O I ℂ) (F' : ∀i,K i),
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ')) =
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) →
      paperGammaMap1405 K Γ' F'=0 →
      finrank ℂ (LinearMap.range (paperSupport1405 K F'))≤finrank ℂ P)
    (g : ℕ) (hG : ∀i,finrank ℂ ((K i)⊓P : Submodule ℂ (E→ℂ))=g)
    (C : H→I→ℂ) (row : H→E)
    (hA : LinearMap.range (Matrix.of (fun z h=>paperSupport1405 K F (C h) z)).mulVecLin=P) :
    finrank ℂ (LinearMap.ker (paperGammaMap1405 K Γ))+Fintype.card O*finrank ℂ P ≤
      finrank ℂ (LinearMap.range (paperNormalRead1520 K Γ F P C row))+Fintype.card I*g := by
  classical
  have hmem (i : I) : (F i).val∈P := by
    rw [←hspan]
    refine ⟨Pi.single i 1,?_⟩
    simp [paperSupport1405,Fintype.linearCombination_apply_single]
  let FP (i : I) : P := ⟨(F i).val,hmem i⟩
  have hFP (i : I) : (FP i).val=(F i).val := rfl
  have hS (v : I→ℂ) : ((Fintype.linearCombination ℂ FP v).val)=paperSupport1405 K F v := by
    simp [paperSupport1405,Fintype.linearCombination_apply,hFP]
  have hs : LinearMap.range (Fintype.linearCombination ℂ FP)=⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    have hy : y.val∈LinearMap.range (paperSupport1405 K F) := by simpa only [hspan] using y.property
    obtain ⟨v,hv⟩ := hy
    exact ⟨v,Subtype.ext ((hS v).trans hv)⟩
  obtain ⟨mv,hmv,hdim⟩ := paper_contact_D1_movement1405 K Γ F P FP
    hFP hspan hs hF hMax hSupportMax g hG
  have hd := paper_normal_read_rank1520 K Γ F P FP hFP C row hA mv hmv
  exact hdim.trans (Nat.add_le_add_right hd _)

#print axioms paper_native_normal_lower1550
end
end RectangularH3.PaperPencil
