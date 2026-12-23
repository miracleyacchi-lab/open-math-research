import PaperContactD1Lower1405
import Pencil719Original1338

namespace RectangularH3.PaperPencil
open Module Matrix LinearMap
noncomputable section
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {I O : Type*} [Fintype I] [Fintype O]

/-- V24 (33), with the physical P selected from the same F.
The positive nullity is supplied by the nonzero actual F, not a
separate caller-chosen deficiency. -/
theorem paper_contact_33_actual1405
    (K : I→Submodule ℂ W) (Γ : Matrix O I ℂ)
    (F : ∀ i,K i) (P : Submodule ℂ W)
    (hspan : LinearMap.range (paperSupport1405 K F)=P)
    (hF : paperGammaMap1405 K Γ F=0) (hFne : F≠0)
    (hMax : ∀ Γ' : Matrix O I ℂ, finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ'))≤
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)))
    (hSupportMax : ∀ (Γ' : Matrix O I ℂ) (F' : ∀ i,K i),
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ')) =
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) →
      paperGammaMap1405 K Γ' F'=0 →
      finrank ℂ (LinearMap.range (paperSupport1405 K F'))≤finrank ℂ P)
    (d g : ℕ) (hK : ∀ i, finrank ℂ (K i)=d)
    (hG : ∀ i, finrank ℂ ((K i)⊓P : Submodule ℂ W)=g) :
    let r : ℚ := Fintype.card I
    let p : ℚ := finrank ℂ P
    let h : ℚ := Fintype.card O
    let D0 : ℚ := max 0 (1+h*p-r*g)
    D0≤p*((d:ℚ)-g) := by
  classical
  dsimp only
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
    refine ⟨v,Subtype.ext ((hS v).trans hv)⟩
  have hs' : Submodule.span ℂ (Set.range FP)=⊤ :=
    (Fintype.range_linearCombination _ _).symm.trans hs
  have low := paper_contact_D1_lower1405 K Γ F P FP hFP hspan hs hF hMax hSupportMax g hG
  have up := paper_contact_D1_upper331405 P K FP hs' d g hK hG
  have hn : 0<finrank ℂ (LinearMap.ker (paperGammaMap1405 K Γ)) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨F,LinearMap.mem_ker.mpr hF⟩,?_⟩
    exact fun h=>hFne (congrArg Subtype.val h)
  have hCard : 0<Fintype.card I := by
    by_contra! hz
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
    apply hFne
    funext i
    exact isEmptyElim i
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hCard
  have hgd : g≤d := by
    rw [←hG i,←hK i]
    exact Submodule.finrank_mono inf_le_left
  have lowQ : (finrank ℂ (LinearMap.ker (paperGammaMap1405 K Γ)) : ℚ)+
      (Fintype.card O : ℚ)*(finrank ℂ P : ℚ)≤
      (finrank ℂ (paperContactMovement1405 P K FP) : ℚ)+(Fintype.card I : ℚ)*g := by
    exact_mod_cast low
  have upQ : (finrank ℂ (paperContactMovement1405 P K FP) : ℚ)≤
      (finrank ℂ P : ℚ)*((d:ℚ)-g) := by
    have hq : (finrank ℂ (paperContactMovement1405 P K FP) : ℚ)≤ (finrank ℂ P : ℚ)*((d-g : ℕ) : ℚ) := by exact_mod_cast up
    rwa [Nat.cast_sub hgd] at hq
  have hnQ : (1:ℚ)≤(finrank ℂ (LinearMap.ker (paperGammaMap1405 K Γ)) : ℚ) := by
    exact_mod_cast (show 1≤finrank ℂ (LinearMap.ker (paperGammaMap1405 K Γ)) from hn)
  apply max_le_iff.mpr
  constructor
  · exact le_trans (Nat.cast_nonneg _) upQ
  · linarith


/-- Exact (40) consumer. The remaining hSchubert premise is the
physical same-record incidence inequality, not an assumed (33). -/
theorem paper_contact_719_actual_contra1405
    (K : I→Submodule ℂ W) (Γ : Matrix O I ℂ)
    (F : ∀ i,K i) (P : Submodule ℂ W)
    (hspan : LinearMap.range (paperSupport1405 K F)=P)
    (hF : paperGammaMap1405 K Γ F=0) (hFne : F≠0)
    (hMax : ∀ Γ' : Matrix O I ℂ, finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ'))≤
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)))
    (hSupportMax : ∀ (Γ' : Matrix O I ℂ) (F' : ∀ i,K i),
      finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ')) =
        finrank ℂ (LinearMap.range (paperGammaMap1405 K Γ)) →
      paperGammaMap1405 K Γ' F'=0 →
      finrank ℂ (LinearMap.range (paperSupport1405 K F'))≤finrank ℂ P)
    (d g : ℕ) (hK : ∀ i, finrank ℂ (K i)=d)
    (hG : ∀ i, finrank ℂ ((K i)⊓P : Submodule ℂ W)=g)
    (L E c k : ℚ) (hde : (d:ℚ)=E-L)
    (hc : (Fintype.card I : ℚ)=(Fintype.card O : ℚ)+c)
    (hp0 : 0<finrank ℂ P) (hg0 : 0<g)
    (hL : 0<L) (hE : L<E) (hr : E<(Fintype.card I:ℚ))
    (hpC : (finrank ℂ P : ℚ)≤c) (hpE : (finrank ℂ P : ℚ)<E)
    (hw0 : (g:ℚ)≤finrank ℂ P)
    (hwL : (finrank ℂ P : ℚ)-g<L)
    (hce : c*E≤(Fintype.card I:ℚ)*L) (hk : 0<k)
    (hk1 : E^2≤k*(E-L)*L)
    (hk2 : E*(Fintype.card I:ℚ)≤k*L*((Fintype.card I:ℚ)-E))
    (hk3 : E*(Fintype.card I:ℚ)≤k*(E-L)*((Fintype.card I:ℚ)-E))
    (hSchubert :
      let r : ℚ := Fintype.card I
      let p : ℚ := finrank ℂ P
      let h : ℚ := Fintype.card O
      max 0 (1+h*p-r*g)+k*(L-(p-g))*g≤p*(E-p)) : False := by
  let r : ℚ := Fintype.card I
  let p : ℚ := finrank ℂ P
  let h : ℚ := Fintype.card O
  let D0 : ℚ := max 0 (1+h*p-r*g)
  have h33 := paper_contact_33_actual1405 K Γ F P hspan hF hFne hMax hSupportMax d g hK hG
  change D0≤p*((d:ℚ)-g) at h33
  rw [hde] at h33
  have hD0 : 0≤D0 := le_max_left _ _
  have hD1 : 1+r*(p-g)-c*p≤D0 := by
    have hm : 1+h*p-r*g≤D0 := le_max_right _ _
    change r=h+c at hc
    calc
      _ = 1+h*p-r*g := by rw [hc]; ring
      _ ≤ D0 := hm
  exact pencil719_original1338 L E r c p g D0 k hL hE hr
    (by change (0:ℚ)<(finrank ℂ P:ℚ); exact_mod_cast hp0) hpC hpE (sub_nonneg.mpr hw0) hwL
    (by exact_mod_cast hg0) hce hk hk1 hk2 hk3 hD0 hD1 h33 hSchubert

#print axioms paper_contact_719_actual_contra1405

#print axioms paper_contact_33_actual1405
end
end RectangularH3.PaperPencil
