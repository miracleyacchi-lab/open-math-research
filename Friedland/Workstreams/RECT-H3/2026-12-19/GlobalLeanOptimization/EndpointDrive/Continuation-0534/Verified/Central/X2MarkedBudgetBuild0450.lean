import X2MarkedPhysicalBuild0450
import X2ActualMarkedShortBudget0450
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

/-- Every dimensional input of the actual physical constructor comes from
the original marked-short budget and original labelled plane sizes.
The short-room hypothesis is the literal column inequality, not an
unproved rank assertion. -/
theorem x2_marked_short_record_from_budget0450
    (d r dj rj m Mi Mj Mg p pi K dNext dOut b : ℕ)
    (hBudget : MarkedShortBudget0450 d r dj rj m Mi Mj Mg p pi K dNext dOut b)
    (hBi : Fintype.card B=p) (hBj : Fintype.card C=pi)
    (hFi : Fintype.card Fi=Mi) (hFj : Fintype.card Fj=Mj)
    (hKI : Fintype.card I=K) (hH : finrank k H=b)
    (Ui Ug : Submodule k H) (P : H→ₗ[k](I→k))
    (hUi : finrank k Ui=Mi) (hUg : finrank k Ug=Mg)
    (hPU : P.ker=Ug) (hP : Function.Surjective (P.comp Ui.subtype))
    (sl : Fi→k) (sI sJ : k) (sj : Fj→k) (starj : Tj)
    (hs : Function.Injective sl) (hsj : Function.Injective sj)
    (hI : ∀ l : B,sl (.inl l)≠0) (hIs : 0≠sI)
    (hJ : ∀ l : C,sj (.inl l)≠sJ) (hJs : sJ≠sj (.inr (.inr starj)))
    (hShort : Fintype.card B+Fintype.card Ti+Fintype.card (Qj⊕Tj)≤Fintype.card J) :
    Nonempty (MarkedShortPhysical0450 (J:=J) d r dj rj m dNext dOut Ui Ug P sl sj sI sJ starj) := by
  have hFidim : finrank k (Fi→k)=Mi := (Module.finrank_fintype_fun_eq_card k).trans hFi
  have hFjdim : finrank k (Fj→k)=Mj := (Module.finrank_fintype_fun_eq_card k).trans hFj
  have hIdim : finrank k (I→k)=K := (Module.finrank_fintype_fun_eq_card k).trans hKI
  have hq : finrank k (H⧸Ui)=b-Mi := by
    have h := Ui.finrank_quotient_add_finrank
    rw [hUi,hH] at h
    omega
  exact x2_build_marked_short_physical0450 d r m dNext dOut dj rj hBudget.hr hBudget.hrj
    (hBi.symm ▸ hBudget.hbud) (hBi.symm ▸ hBudget.hgt)
    (hFi.symm ▸ hBudget.hCap) hBudget.hSmall
    (hBj.symm ▸ hBudget.hbudj) (hBj.symm ▸ hBudget.hgtj)
    sl 0 sI hs hI hIs (fun _=>0) (fun _=>0) Ui Ug P hPU
    (by rw [hUi,hUg]; exact hBudget.hGap) hP (hUi.trans hFidim.symm)
    (by rw [hIdim,add_comm]; exact hBudget.hK) hShort hBudget.hW hBudget.hN
    (by rw [hH,hUi]; exact hBudget.hNextDim)
    (by rw [hH,hUi]; exact hBudget.hOutDim)
    (fun h=>hBudget.hPos (by rwa [hUg,hUi] at h))
    sj sJ starj hsj hJ hJs
    (by rw [hIdim]; exact hBudget.hRoomj)
    (by rw [hIdim,hFjdim]; exact hBudget.hKj)
    (by rw [hFjdim,hIdim]; exact hBudget.hSmallj)
    (by rw [hFjdim,hq]; exact hBudget.hDimj)
#print axioms x2_marked_short_record_from_budget0450
end RectangularH3.X2
