import SplitPilotRawChart161
import SplitOneDonor162

namespace RectangularH3.SmallWide.Split164
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split160.Pilot09
open RectangularH3.SmallWide.Split161 RectangularH3.SmallWide.Split161.Pilot09
open RectangularH3.SmallWide.Split162
open Matrix
noncomputable section

abbrev Repair13 (h : Fin 6) := Fin (h.val+1) ⊕ Fin (14-h.val)
abbrev Rows13 (h : Fin 6) := Repair13 h ⊕ Fin 12
def axes13 (h : Fin 6) : Rows13 h ≃ Fin 27 :=
  (Equiv.sumCongr ((finSumFinEquiv).trans (finCongr (show h.val+1+(14-h.val)=15 by omega)))
    (Equiv.refl (Fin 12))).trans finSumFinEquiv

def unit13 (h : Fin 6) : Fin (h.val+1) ↪ Fin 40 where
  toFun i := ⟨15+i.val,by have := i.isLt; omega⟩
  inj' := by intro i j e; apply Fin.ext; have he := congrArg Fin.val e; change 15+i.val=15+j.val at he; omega

def survival13 (h : Fin 6) : Fin (14-h.val) ↪ Fin 14 where
  toFun i := ⟨h.val+i.val,by have := i.isLt; omega⟩
  inj' := by intro i j e; apply Fin.ext; have he := congrArg Fin.val e; change h.val+i.val=h.val+j.val at he; omega

def coeff13 (h : Fin 6) (E : Fin 26 ⊕ Fin 14 ≃ Fin 40)
    (A : Matrix (Fin 40) (Fin 26) ℂ) : Repair13 h → Fin 40 → ℂ :=
  Sum.elim (fun j => Pi.single (unit13 h j) 1)
    (fun j => coreMask 15 (donorFrame E A (survival13 h j)))

theorem same_frame_family13 :
    ∃ E : Fin 26 ⊕ Fin 14 ≃ Fin 40, (∀ i,outPart E i=fixed i) ∧
      ∀ h, LinearIndependent ℂ (coeff13 h E seed) := by
  obtain ⟨E,hE⟩ := packet_pivot_equiv97 (show 26+14=40 by decide) fixed
  let coreFree : Fin 14 ↪ Fin 40 := Fin.castLEEmb (by decide)
  obtain ⟨E₀,hE₀⟩ := packet_pivot_equiv97 (show 26+14=40 by decide) coreFree
  refine ⟨E,hE,fun h => slot_fixed_frame_independent seed E E₀ (seed_det _) (seed_det _) 15 ?_
    (unit13 h) (fun j => by change 15≤15+j.val; omega) (survival13 h)⟩
  intro j
  rw [hE₀]
  change j.val<15
  omega

set_option maxHeartbeats 400000 in
theorem axes_for_family13 (E : Fin 26 ⊕ Fin 14 ≃ Fin 40)
    (hc : ∀ h,LinearIndependent ℂ (coeff13 h E seed))
    (E₁ : Fin 40 ⊕ Fin 26 ≃ Fin 66) (E₂ : Fin 39 ⊕ Fin 27 ≃ Fin 66)
    (hd : ∀ i j,outPart E₁ i≠outPart E₂ j) (h : Fin 6) :
    let H := literalHeadQuotient (b:=66) E₁ (coordHead E₁)
    let F := literalHeadQuotient (b:=66) E₂ (coordHead E₂)
    ∃ (Y : Matrix (Fin 40) (Fin 66) ℂ) (O : Fin 12 → Fin 66 → ℂ),
      Y*H=seed ∧
      (∀ j,vecMul (vecMul (coeff13 h E (Y*H) j) Y) F=axis (axes13 h (.inl j))) ∧
      ∀ j,vecMul (O j) F=axis (axes13 h (.inr j)) :=
by
  let H : Matrix (Fin 66) (Fin 26) ℂ := literalHeadQuotient (b:=66) (s:=40) E₁ (coordHead E₁)
  let F : Matrix (Fin 66) (Fin 27) ℂ := literalHeadQuotient (b:=66) (s:=39) E₂ (coordHead E₂)
  have ha : Function.Surjective (fun x : Fin 66 → ℂ => (vecMul x H,vecMul x F)) :=
    two_coordinate_quotients_onto (b:=66) (s:=40) (t:=39) E₁ E₂ hd
  exact one_donor_projected_axes (J:=Repair13 h) (O:=Fin 12) H F ha seed (coeff13 h E) (hc h) (axes13 h)

#print axioms same_frame_family13
#print axioms axes_for_family13
end
end RectangularH3.SmallWide.Split164
