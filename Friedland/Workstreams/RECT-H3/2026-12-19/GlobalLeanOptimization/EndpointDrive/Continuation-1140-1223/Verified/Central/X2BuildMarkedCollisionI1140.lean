import X2CompleteMarkedCollisionI1140
import X2ActualShortPrimaryAvoid1140
namespace RectangularH3.X2
open LinearMap Module Submodule TensorProduct
open scoped BigOperators
variable {k B Qi Ti C Qj Tj I J H : Type*}
  [Field k] [Infinite k] [Fintype B] [Fintype Qi] [Fintype Ti]
  [DecidableEq B] [DecidableEq Qi] [DecidableEq Ti]
  [Fintype C] [Fintype Qj] [Fintype Tj] [Subsingleton Tj]
  [DecidableEq C] [DecidableEq Qj] [DecidableEq Tj]
  [Fintype I] [Fintype J] [DecidableEq J]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
local notation "Fi" => B ⊕ (Qi ⊕ Ti)
local notation "Fj" => C ⊕ (Qj ⊕ Tj)
local notation "Ej" => (Fj → k)

theorem x2_build_marked_collision_i1140
    (d r m dNext dOut dj rj : ℕ) (hr : r≤d) (hrj : rj≤dj)
    (hbudget : 2*d-r≤Fintype.card B) (hgt : d<Fintype.card B)
    (hCap : d+m≤Fintype.card Fi) (hSmall : d-r≤m)
    (hjBudget : 2*dj-rj≤Fintype.card C) (hjgt : dj<Fintype.card C)
    (sl : Fi→k) (sᵢ₀ sᵢ₁ : k) (hs : Function.Injective sl)
    (h₀ : ∀ l : B,sl (.inl l)≠sᵢ₀) (ha : sᵢ₀≠sᵢ₁)
    (routine : Qi→J→k) (basicSecondary : C→J→k)
    (Ui Ug : Submodule k H) (P : H→ₗ[k](I→k))
    (hPU : P.ker=Ug) (hGap : finrank k Ui≤finrank k Ug+1)
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hUi : finrank k Ui=finrank k (Fi→k))
    (hK : 1+d≤finrank k (I→k))
    (hShort : Fintype.card B+Fintype.card Ti+Fintype.card (Qj⊕Tj)≤Fintype.card J)
    (hW : d≤dNext) (hN : m≤dOut)
    (hNextDim : dNext=d+(finrank k H-finrank k Ui))
    (hOutDim : dOut=m+(finrank k H-finrank k Ui))
    (hPos : finrank k Ug<finrank k Ui→d-r<m) (hRankN : m≤finrank k (I→k))
    (sj : Fj→k) (sj₀ : k) (starj : Tj)
    (hsj : Function.Injective sj) (hsep : ∀ c : C,sj (.inl c)≠sj₀)
    (hAj : sj₀≠sj (.inr (.inr starj)))
    (hRoomj : dj+1≤finrank k (I→k)) (hKj : finrank k (I→k)≤finrank k Ej)
    (hSmallj : dj-rj≤finrank k Ej-finrank k (I→k))
    (hDimj : finrank k Ej-dj=finrank k (H⧸Ui)) :
    ∃ phys : MarkedShortPhysical0450 (J:=J) d r dj rj m dNext dOut Ui Ug P sl sj sᵢ₁ sj₀ starj,
      Disjoint (Ug⊓phys.Out) (Ug⊓Ui) := by
  have hNext : finrank k Ui+(dNext-d)≤finrank k H := by
    have hu := Submodule.finrank_le Ui
    omega
  have hOut : finrank k Ui+(dOut-m)≤finrank k H := by
    have hu := Submodule.finrank_le Ui
    omega
  obtain ⟨a,b,Del,z',Di,Ψ,Next,Out,N,
    hb,hd,hm,hSN,hNW,_,_,hnz,hSep,hnd,_,_,_,hnK,_,
    hDel,hz,hkill,hzb,hYi,hS,hD,hRi,hLead⟩ :=
    actual_short_primary_avoid_1140 (U:=Qj⊕Tj)
      d r m dNext dOut hr hbudget hgt hCap hSmall sl sᵢ₀ sᵢ₁ hs h₀ ha
      routine basicSecondary Ui P hP hUi hK hShort hW hN hNext hOut (finrank k Ug<finrank k Ui) hPos hRankN
  let w := massStripeW1352 (k:=k) a b
  let wp := fun t : Fin (d-r)=>w (.inl t)
  obtain ⟨a',b',Jj,hb',hbp',hJ,hY,hQ,hJW,_,hJWs,hB,hH₀⟩ :=
    x2_plain_marked_geometric_H00338 Di w wp Ui P dj rj hrj hjBudget hjgt
      sj sj z' sj₀ starj hsj hsep hAj hP hRoomj hKj hSmallj hDimj.le
      Del.mkQ hz hkill hLead
  have hJOut : (P.ker.mkQ.comp Jj).ker=(P.comp Jj).ker := by
    ext x
    change P.ker.mkQ (Jj x)=0 ↔ P (Jj x)=0
    exact Submodule.Quotient.mk_eq_zero P.ker
  let Jp := Ui.subtype.comp Ψ.toLinearMap
  have hJpI : Function.Injective Jp := Subtype.val_injective.comp Ψ.injective
  have hJpR : Jp.range=Ui := by
    ext x
    constructor
    · rintro ⟨w,rfl⟩
      exact (Ψ w).2
    · intro hx
      refine ⟨Ψ.symm ⟨x,hx⟩,?_⟩
      exact congrArg Subtype.val (Ψ.apply_symm_apply ⟨x,hx⟩)
  let v := massStripeW1352 (k:=k) a' b'
  have hv : LinearIndependent k v := mass_stripe_primary_independent1352 a' b' hb'
  exact x2_complete_marked_collision_i1140 d r dj rj m dNext dOut hrj Ui Ug P sl sj sᵢ₁ sj₀ starj
    hsj hPU hGap hNextDim hOutDim hDimj Jp Jj Di z' w v Next N
    hJpI hJpR hnd hd hm hSN hNW hnK hnz hSep hYi hS hD hv hJ hY hQ hJOut hJW hJWs hB hH₀

#print axioms x2_build_marked_collision_i1140
end RectangularH3.X2
