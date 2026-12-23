import X2BuildMarkedCollisionI1140
import X2ActualMarkedShortBudget0450
import X2ActualReceiverPlane0450
import X2InitialOwnerSlopes1818
import X2PaperOriginalLabels2159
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
theorem x2_marked_collision_i_record_from_budget1140
    (d r dj rj m Mi Mj Mg p pi K dNext dOut b : ℕ)
    (hBudget : MarkedShortBudget0450 d r dj rj m Mi Mj Mg p pi K dNext dOut b) (hmK : m≤K)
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
    ∃ phys : MarkedShortPhysical0450 (J:=J) d r dj rj m dNext dOut Ui Ug P sl sj sI sJ starj,
      Disjoint (Ug⊓phys.Out) (Ug⊓Ui) := by
  have hFidim : finrank k (Fi→k)=Mi := (Module.finrank_fintype_fun_eq_card k).trans hFi
  have hFjdim : finrank k (Fj→k)=Mj := (Module.finrank_fintype_fun_eq_card k).trans hFj
  have hIdim : finrank k (I→k)=K := (Module.finrank_fintype_fun_eq_card k).trans hKI
  have hq : finrank k (H⧸Ui)=b-Mi := by
    have h := Ui.finrank_quotient_add_finrank
    rw [hUi,hH] at h
    omega
  exact x2_build_marked_collision_i1140 d r m dNext dOut dj rj hBudget.hr hBudget.hrj
    (hBi.symm ▸ hBudget.hbud) (hBi.symm ▸ hBudget.hgt)
    (hFi.symm ▸ hBudget.hCap) hBudget.hSmall
    (hBj.symm ▸ hBudget.hbudj) (hBj.symm ▸ hBudget.hgtj)
    sl 0 sI hs hI hIs (fun _=>0) (fun _=>0) Ui Ug P hPU
    (by rw [hUi,hUg]; exact hBudget.hGap) hP (hUi.trans hFidim.symm)
    (by rw [hIdim,add_comm]; exact hBudget.hK) hShort hBudget.hW hBudget.hN
    (by rw [hH,hUi]; exact hBudget.hNextDim)
    (by rw [hH,hUi]; exact hBudget.hOutDim)
    (fun h=>hBudget.hPos (by rwa [hUg,hUi] at h)) (by rw [hIdim]; exact hmK)
    sj sJ starj hsj hJ hJs
    (by rw [hIdim]; exact hBudget.hRoomj)
    (by rw [hIdim,hFjdim]; exact hBudget.hKj)
    (by rw [hFjdim,hIdim]; exact hBudget.hSmallj)
    (by rw [hFjdim,hq]; exact hBudget.hDimj)
#print axioms x2_marked_collision_i_record_from_budget1140
end RectangularH3.X2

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
theorem x2_original_marked_collision_i_physical1140
    (d r dj rj m Mi Mj Mg p pi K dNext dOut b : ℕ)
    (hBudget : MarkedShortBudget0450 d r dj rj m Mi Mj Mg p pi K dNext dOut b) (hmK : m≤K)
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
      finrank k Ui=Mi ∧ finrank k Ug=Mg ∧ P.ker=Ug ∧ Ui⊔Ug=⊤ ∧
      ∃ phys : MarkedShortPhysical0450 (J:=J) d r dj rj m dNext dOut Ui Ug P sl sj sI sJ starj,
        Disjoint (Ug⊓phys.Out) (Ug⊓Ui) := by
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
  have hTopU : Ui⊔Ug=⊤ := by
    apply top_unique
    intro x _
    obtain ⟨u,hu⟩ := hP (P x)
    have he : P (u:H)=P x := hu
    refine Submodule.mem_sup.mpr ⟨(u:H),u.property,x-u,?_,?_⟩
    · change x-(u:H)∈Jref.range
      rw [←hPU]
      change P (x-(u:H))=0
      rw [map_sub,he,sub_self]
    · abel
  refine ⟨Ui,Ug,P,hUi,hUg,hPU,hTopU,?_⟩
  exact x2_marked_collision_i_record_from_budget1140 d r dj rj m Mi Mj Mg p pi K dNext dOut b
    hBudget hmK hBi hBj hFi hFj hKI hH Ui Ug P hUi hUg hPU hP
    sl sI sJ sj starj hs hsj hI hIs hJ hJs hShort

#print axioms x2_original_marked_collision_i_physical1140
end RectangularH3.X2

namespace RectangularH3.X2
open LinearMap Module Submodule RectangularH3.EarlyTransport46
variable {a b R : ℕ} {B Q T : Fin a→Type} {IZ J : Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [Fintype IZ] [Fintype J] [DecidableEq J]
local notation "F" => Site0203 B Q T
local notation "SL" => x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)

/-- Actual native marked short input from the original integer ledger
and its literal label counts. No arbitrary geometric plane, quotient,
physical record, or rank witness appears as an input. -/
theorem x2_marked_collision_i_original_input1140
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (i j g : Fin a)
    (hGi : G i=g) (hjN : finRotate a j=i) (hjO : (G.trans (finRotate a)) j=g)
    [Subsingleton (T j)] (starI : T i) (starJ : T j)
    (y : Fin a→ℕ) :
    let M:=balancedOwner100 a R
    let d:=fun u=>M u+M (finRotate a u)-b
    let out:=G.trans (finRotate a)
    let o:=fun u=>M u+M (out u)-b
    let q:=fun u=>y u/d u
    let rem:=fun u=>y u%d u
    let eps:=fun u=>if rem u=0 then 0 else 1
    let r:=fun u=>if rem u=0 then d u else rem u
    let p:=fun u=>M u-q u-eps u
    (∀u,2≤d u) → (∀u,d u<b-M (G u)) → (∀u,d u<b-M (out u)) →
    (∀u,b-M (G u)+3≤p u) → (∀u,0<rem u→2*d u-rem u≤p u) →
    (∀u,Fintype.card (B u)=p u) → (∀u,Fintype.card (Q u)=q u) →
    (∀u,Fintype.card (T u)=eps u) →
    Fintype.card IZ=b-M g →
    p i+eps i+q j+eps j≤Fintype.card J →
    ∃ (Ui Ug : Submodule ℂ (Fin b→ℂ)) (P : (Fin b→ℂ)→ₗ[ℂ](IZ→ℂ)),
      finrank ℂ Ui=M i ∧ finrank ℂ Ug=M g ∧ P.ker=Ug ∧ Ui⊔Ug=⊤ ∧
      ∃ phys : MarkedShortPhysical0450 (J:=J) (d i) (r i) (d j) (r j) (o i)
        (M (finRotate a i)) (M (out i)) Ui Ug P (SL i) (SL j)
        (SL i (.inr (.inr starI))) 0 starJ, Disjoint (Ug⊓phys.Out) (Ug⊓Ui) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro M d out o q rem eps r p hD hK hOut hBasic hMass hB hQ hT hIZ hShort
  obtain ⟨hM,hPair,_⟩ := x2_paper_floor_cotype2159 ha G hD hOut
  have hSites (u : Fin a) : Fintype.card (F u)=M u := by
    have hp := (x2_paper_floor_marked_inputs2159 (y:=y u) ha u (G u)
      (hPair u (finRotate a u)) (hPair u (out u))
      (hD u) (hK u) (hOut u) (hBasic u) (hMass u)).1
    change p u+q u+eps u=M u at hp
    simpa only [Site0203,Fintype.card_sum,hB,hQ,hT,Nat.add_assoc] using hp
  let sl := SL
  have hs (u : Fin a) : Function.Injective (sl u) := by
    intro l l' hl
    have he : (Fintype.equivFin (F u) l).val+1=(Fintype.equivFin (F u) l').val+1 :=
      Nat.cast_injective hl
    exact (Fintype.equivFin (F u)).injective (Fin.ext (Nat.add_right_cancel he))
  have hz (u : Fin a) (l : F u) : sl u l≠0 := by
    intro h
    have he : (Fintype.equivFin (F u) l).val+1=0 :=
      Nat.cast_injective (R:=ℂ) (h.trans Nat.cast_zero.symm)
    omega
  have hBudget := x2_actual_marked_short_budget0450 ha G i j g hGi hjN hjO y hD hK hOut hBasic hMass
  have hBsum : Fintype.card (B i)+Fintype.card (T i)+Fintype.card (Q j⊕T j)≤Fintype.card J := by
    simpa only [Fintype.card_sum,hB,hQ,hT,Nat.add_assoc] using hShort
  have hmK : o i≤b-M g := by
    have h1 := balanced_owner_bounds100 ha (R:=R) (finRotate a i)
    have h2 := balanced_owner_bounds100 ha (R:=R) (out i)
    change R/a≤M (finRotate a i) ∧ M (finRotate a i)≤R/a+1 at h1
    change R/a≤M (out i) ∧ M (out i)≤R/a+1 at h2
    have h3 := hK i
    change M i+M (finRotate a i)-b < b-M (G i) at h3
    rw [hGi] at h3
    change M i+M (out i)-b≤b-M g
    omega
  refine x2_original_marked_collision_i_physical1140 (d i) (r i) (d j) (r j) (o i)
    (M i) (M j) (M g) (p i) (p j) (b-M g) (M (finRotate a i)) (M (out i)) b hBudget hmK
    (hB i) (hB j) (hSites i) (hSites j) hIZ
    (by simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin])
    (Nat.add_sub_of_le (hM g)) (Nat.sub_le_iff_le_add.mpr (hPair i g)) (hM i)
    (sl i) (sl i (.inr (.inr starI))) 0 (sl j) starJ
    (hs i) (hs j) (fun l=>hz i _) (Ne.symm (hz i _))
    (fun l=>hz j _) (Ne.symm (hz j _)) hBsum

#print axioms x2_marked_collision_i_original_input1140
end RectangularH3.X2
