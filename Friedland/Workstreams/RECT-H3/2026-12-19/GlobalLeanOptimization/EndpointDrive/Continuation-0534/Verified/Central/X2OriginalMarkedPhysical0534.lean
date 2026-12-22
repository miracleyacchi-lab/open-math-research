import X2MarkedBudgetBuild0450
import X2ActualReceiverPlane0450
namespace RectangularH3.X2
open LinearMap Module Submodule
variable {k B Qi Ti C Qj Tj I J H : Type*}
  [Field k] [Infinite k] [Fintype B] [Fintype Qi] [Fintype Ti]
  [DecidableEq B] [DecidableEq Qi] [DecidableEq Ti]
  [Fintype C] [Fintype Qj] [Fintype Tj] [Subsingleton Tj]
  [DecidableEq C] [DecidableEq Qj] [DecidableEq Tj]
  [Fintype I] [Fintype J] [DecidableEq J]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
local notation "Fi" => B⊕(Qi⊕Ti)
local notation "Fj" => C⊕(Qj⊕Tj)

/-- From the exact owner/card budget choose actual Ui,Ug and a surjective
quotient with kernel Ug, then the marked-short physical record, all in
the one original ambient. No arbitrary fixed Ui or projection is assumed. -/
theorem x2_original_marked_physical0534
    (d r dj rj m Mi Mj Mg p pi K dNext dOut b : ℕ)
    (hBudget : MarkedShortBudget0450 d r dj rj m Mi Mj Mg p pi K dNext dOut b)
    (hBi : Fintype.card B=p) (hBj : Fintype.card C=pi)
    (hFi : Fintype.card Fi=Mi) (hFj : Fintype.card Fj=Mj)
    (hKI : Fintype.card I=K) (hH : finrank k H=b)
    (hSplit : Mg+K=b) (hLo : K≤Mi) (hHi : Mi≤b)
    (sl : Fi→k) (sI sJ : k) (sj : Fj→k) (starj : Tj)
    (hs : Function.Injective sl) (hsj : Function.Injective sj)
    (hI : ∀l : B,sl (.inl l)≠0) (hIs : 0≠sI)
    (hJ : ∀l : C,sj (.inl l)≠sJ) (hJs : sJ≠sj (.inr (.inr starj)))
    (hShort : Fintype.card B+Fintype.card Ti+Fintype.card (Qj⊕Tj)≤Fintype.card J) :
    ∃ (Ui Ug : Submodule k H) (P : H→ₗ[k](I→k)),
      finrank k Ui=Mi ∧ finrank k Ug=Mg ∧ P.ker=Ug ∧
      Nonempty (MarkedShortPhysical0450 (J:=J) d r dj rj m dNext dOut Ui Ug P sl sj sI sJ starj) := by
  classical
  let Fg := Fin Mg
  have hDim : finrank k H=finrank k ((Fg→k)×(I→k)) := by
    rw [hH,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card,hKI]
    simpa only [Fg,Fintype.card_fin] using hSplit.symm
  let SY := LinearEquiv.ofFinrankEq H ((Fg→k)×(I→k)) hDim
  let Jref : (Fg→k)→ₗ[k]H := SY.symm.toLinearMap.comp (LinearMap.inl k (Fg→k) (I→k))
  have hTopEq : frameTop0203 SY Jref=LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (SY (SY.symm (x,0))).1=x
    rw [SY.apply_symm_apply]
  have hTop : Function.Bijective (frameTop0203 SY Jref) := by
    rw [hTopEq]
    exact Function.bijective_id
  let Ug := Jref.range
  let P := actualNormalizedQuot0203 SY Jref hTop
  have hRefI : Function.Injective Jref := by
    intro x y h
    apply hTop.1
    change (SY (Jref x)).1=(SY (Jref y)).1
    rw [h]
  have hUg : finrank k Ug=Mg := by
    change finrank k Jref.range=Mg
    rw [LinearMap.finrank_range_of_inj hRefI,Module.finrank_fintype_fun_eq_card]
    simp [Fg]
  have hIdim : finrank k (I→k)=K := (Module.finrank_fintype_fun_eq_card k).trans hKI
  obtain ⟨hPU,Ui,hUi,hP⟩ := x2_actual_receiver_plane0450 SY Jref hTop Mi
    (by rw [hIdim];exact hLo) (by rw [hH];exact hHi)
  refine ⟨Ui,Ug,P,hUi,hUg,hPU,?_⟩
  exact x2_marked_short_record_from_budget0450 d r dj rj m Mi Mj Mg p pi K dNext dOut b
    hBudget hBi hBj hFi hFj hKI hH Ui Ug P hUi hUg hPU hP
    sl sI sJ sj starj hs hsj hI hIs hJ hJs hShort

#print axioms x2_original_marked_physical0534
end RectangularH3.X2
