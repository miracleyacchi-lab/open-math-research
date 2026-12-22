import X2CotypeTargetIntersection1949
import X2CotypeOwnerRankTarget1949
import X2CotypeOwnerFrameRange1858
import X2CotypePhysicalTargetPoint1419

namespace RectangularH3.X2
open Matrix MvPolynomial Module LinearMap Submodule

variable {K B T J A D E U WC N V₁ V₂ V₃ Ω : Type} [Field K]
  [Fintype B] [Fintype T] [Fintype A] [Fintype D] [Fintype U] [Fintype E]
  [Fintype N] [Fintype V₁] [Fintype V₂] [Fintype V₃]
  [DecidableEq B] [DecidableEq T] [DecidableEq N]
  [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]

local notation "F" => (B⊕T)
local notation "CN" => ((N ↪ (V₃ ⊕ V₁)) × (V₃ ⊕ V₁))
local notation "CO" => ((N ↪ (V₃ ⊕ V₂)) × (V₃ ⊕ V₂))
local notation "Slot" => CotypeOwnerSlot1444 B T J A D U E WC CN CO V₃

/-- Supply the physical g frame at the unchanged local H₀ ambient
point. Start with one original source slot bank; only target coefficients
are selected, and the resulting injective frame spans exactly Ug. -/
theorem x2_fixed_receiver_target2113
    (t : Slot → K) (star : T) (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (Own : Matrix N V₃ (MvPolynomial Ω K))
    (Next : Matrix N V₁ (MvPolynomial Ω K))
    (Out : Matrix N V₂ (MvPolynomial Ω K))
    (x : Ω → K) (hs : (cotypeOwnerSource1444 t star e).det ≠ 0) :
    let Ug := LinearMap.range (Own.map (eval x)).mulVecLin
    let UN := LinearMap.range (Next.map (eval x)).mulVecLin
    let UO := LinearMap.range (Out.map (eval x)).mulVecLin
    let NB := (cotypeUniversalIntersection1352 Own Next).map (eval x)
    let OB := (cotypeUniversalIntersection1352 Own Out).map (eval x)
    Ug ⊔ UN = ⊤ → Ug ⊔ UO = ⊤ → Disjoint (Ug ⊓ UN) (Ug ⊓ UO) →
    Fintype.card A = finrank K Ug + finrank K UN - finrank K (N → K) →
    Fintype.card (D⊕U) = finrank K Ug + finrank K UO - finrank K (N → K) →
    finrank K Ug = Fintype.card F →
    ∃ v : Slot → K,
      let Gmat := cotypeOwnerFrame1444 v star e NB OB (Own.map (eval x))
      Function.Injective Gmat.mulVecLin ∧ Gmat.mulVecLin.range = Ug ∧
      cotypeOwnerSource1444 v star e = cotypeOwnerSource1444 t star e ∧
      (∀ l,v (.slope l) = t (.slope l)) ∧ (∀ l,v (.speed l) = t (.speed l)) ∧
      (∀ l j,v (.third l j) = t (.third l j)) ∧ v .anchor = t .anchor := by
  intro Ug UN UO NB OB hn ho hdis ha hd hm
  have he : finrank K Ug = Fintype.card A + Fintype.card (D⊕U) + Fintype.card E := by
    rw [hm,Fintype.card_congr e]
    simp only [Fintype.card_sum,Nat.add_assoc]
  obtain ⟨c,hc,hcn,hco,hce⟩ :=
    x2_cotype_target_intersection1949 Ug UN UO hdis hn ho ha hd he
  have hNB : NB.mulVecLin.range = Ug ⊓ UN := cotype_physical_target_point1419 Own Next x hn
  have hOB : OB.mulVecLin.range = Ug ⊓ UO := cotype_physical_target_point1419 Own Out x ho
  obtain ⟨X,Y,Z,hf⟩ := x2_cotype_owner_rank_target1949 t star e NB OB (Own.map (eval x)) hs c hc
    (by rw [hNB]; exact hcn) (by rw [hOB]; exact hco) hce
  let v := x2SetCotypeOwnerTarget1444 t X Y Z
  let Gmat := cotypeOwnerFrame1444 v star e NB OB (Own.map (eval x))
  have hI : Function.Injective Gmat.mulVecLin := hf
  have hR : Gmat.mulVecLin.range ≤ Ug :=
    x2_cotype_owner_frame_range1858 v star e NB OB _ (by rw [hNB]; exact inf_le_left)
      (by rw [hOB]; exact inf_le_left)
  have hD : finrank K Gmat.mulVecLin.range = finrank K Ug := by
    rw [LinearMap.finrank_range_of_inj hI,Module.finrank_fintype_fun_eq_card,hm]
  refine ⟨v,hI,Submodule.eq_of_le_of_finrank_le hR hD.ge,rfl,fun _ => rfl,fun _ => rfl,
    fun _ _ => rfl,rfl⟩

#print axioms x2_fixed_receiver_target2113
end RectangularH3.X2
