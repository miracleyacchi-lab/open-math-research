import X2LongAlignedMarkedOriginalFin1550
import X2LongMarkedPhysicalStruct1550
import X2ActualReceiverPlane0450
import X2ActualMarkedShortBudget0450

namespace RectangularH3.X2
open scoped BigOperators
open Module Submodule LinearMap TensorProduct

/-- Construct the original receiver plane and actual long marked
physical fields directly from the numerical owner budget, with the
correct column-rank direction of paper (75). -/
theorem x2_long_marked_physical_input1550
    {p u e p' u' e' ell l q K d r d' r' m nNext nOut b Mi Mj Mg : ℕ}
    (he' : e'=1) (hEll : ell=l+u'+e') (starJ : Fin e')
    (hBudget : MarkedShortBudget0450 d r d' r' m Mi Mj Mg p p' K nNext nOut b)
    (hMi : Mi=p+u+e) (hMj : Mj=p'+u'+e')
    (hSplit : Mg+K=b) (hLo : K≤Mi) (hHi : Mi≤b)
    (hl : 0<l) (hq : 2≤q) (he : e≤1) (hP : p+e=q*l)
    (hpK : K+3≤p) (hbudget : (p+e)*(d+1)≤K*l) :
    ∃ (Ui Ug : Submodule ℂ (Fin b→ℂ)) (Pg : (Fin b→ℂ)→ₗ[ℂ](Fin K→ℂ)),
      finrank ℂ Ui=Mi ∧ finrank ℂ Ug=Mg ∧ Pg.ker=Ug ∧
      Nonempty (LongMarkedPhysical1550 p u e p' u' e' ell K d r d' r' m nNext nOut Ui Ug Pg starJ) := by
  classical
  let Fg := Fin Mg
  have hDim : finrank ℂ (Fin b→ℂ)=finrank ℂ ((Fg→ℂ)×(Fin K→ℂ)) := by
    simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Fg]
    exact hSplit.symm
  let SY := LinearEquiv.ofFinrankEq (Fin b→ℂ) ((Fg→ℂ)×(Fin K→ℂ)) hDim
  let Jref : (Fg→ℂ)→ₗ[ℂ](Fin b→ℂ) := SY.symm.toLinearMap.comp (LinearMap.inl ℂ (Fg→ℂ) (Fin K→ℂ))
  have hTopEq : frameTop0203 SY Jref=LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (SY (SY.symm (x,0))).1=x
    rw [SY.apply_symm_apply]
  have hTop : Function.Bijective (frameTop0203 SY Jref) := by
    rw [hTopEq]; exact Function.bijective_id
  let Ug := Jref.range
  let Pg := actualNormalizedQuot0203 SY Jref hTop
  have hRefI : Function.Injective Jref := by
    intro x y h
    apply hTop.1
    change (SY (Jref x)).1=(SY (Jref y)).1
    rw [h]
  have hUg : finrank ℂ Ug=Mg := by
    change finrank ℂ Jref.range=Mg
    rw [LinearMap.finrank_range_of_inj hRefI,Module.finrank_fintype_fun_eq_card]
    simp [Fg]
  obtain ⟨hPU,Ui,hUi,hPg⟩:=x2_actual_receiver_plane0450 SY Jref hTop Mi
    (by simpa [Module.finrank_fintype_fun_eq_card] using hLo)
    (by simpa [Module.finrank_fintype_fun_eq_card] using hHi)
  have hDim' : p'+u'+e'-d'=finrank ℂ ((Fin b→ℂ)⧸Ui) := by
    rw [←hMj,hBudget.hDimj]
    have hh := Ui.finrank_quotient_add_finrank
    rw [hUi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  obtain ⟨Di,Dj,W,v,s₀,s₁,a₀,Fi,Next,Out,Fj,hData⟩:=
    x2_long_aligned_marked_original_fin1550 he' hEll starJ Ui Ug Pg hPU
      (by rw [hUi,hUg];exact hBudget.hGap) (by rw [hUi,hUg];exact hBudget.hPos) hBudget.hK
      hPg (hUi.trans hMi) hl hq he hP hpK hbudget
      hBudget.hr hBudget.hbud hBudget.hgt hBudget.hSmall (by rw [←hMi];exact hBudget.hCap)
      hBudget.hW hBudget.hN
      (by rw [hUi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin];exact hBudget.hNextDim)
      (by rw [hUi,Module.finrank_fintype_fun_eq_card,Fintype.card_fin];exact hBudget.hOutDim)
      hBudget.hrj hBudget.hbudj hBudget.hgtj hBudget.hRoomj
      (by rw [←hMj];exact hBudget.hKj)
      (by rw [←hMj];exact hBudget.hSmallj) hDim'
  dsimp only at hData
  obtain ⟨hi,_,_,hNZi,hStar,_,hj,hNZj,hNextd,hOutd,hUiNext,hOutUi,hOutUg,hJUi,hJUg,
    hUd,_,_,_,hYi,hYj,hFj,hYjonto,hNextK,hNd,hSN,hNU,_,_,
    hQj,hNWj,_,hNstarj,hv,_,_,hBj,hH0⟩:=hData
  refine ⟨Ui,Ug,Pg,hUi,hUg,hPU,⟨?_⟩⟩
  exact ⟨Di,Dj,W,v,s₀,s₁,a₀,Fi,Fj,Next,Out,hi,hNZi,hStar,hj,hNZj,hFj,hYjonto,
    hNextd,hOutd,hUiNext,hOutUi,hOutUg,hJUi,hJUg,hUd,hNd,hSN,hNU,hNextK,hYi,hYj,hv,hQj,hNWj,
    le_trans (le_of_eq hNstarj.symm) inf_le_left,hBj,hH0⟩

#print axioms x2_long_marked_physical_input1550
end RectangularH3.X2
