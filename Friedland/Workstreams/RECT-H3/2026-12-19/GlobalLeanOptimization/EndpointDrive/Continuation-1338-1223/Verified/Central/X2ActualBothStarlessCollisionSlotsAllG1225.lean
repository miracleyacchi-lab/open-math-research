import X2StarlessCollisionPhysicalRecord1302
import X2StarlessCollisionBudget1302
import X2CollisionThreeSlotConsumer1225
import X2StarlessShortCollisionAmbient1140
import X2ShortH0FromThreeSlots0225
import X2AnchoredMarkedISlots0143
import X2ActiveStarlessOwnerSlots2253
import X2ActualEmptyWPJSlots0225
import X2CollisionTargetAllG1225
import X2SameReceiverTop2159
import X2InitialOwnerSlopes1818

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1
open RectangularH3.EarlyTransport46
open scoped BigOperators

private theorem starless_lift_independent0853
    {B E : Type*} [Fintype B] [Fintype E] (d r : ℕ) (hr : r≤d)
    (w : (Fin (d-r)⊕Fin r)→B→ℂ)
    (hd : finrank ℂ (span ℂ (Set.range (nativeBasicLift0203 (K:=ℂ) (B:=B) (E:=E) ∘ w)))=d) :
    LinearIndependent ℂ (nativeBasicLift0203 (K:=ℂ) (B:=B) (E:=E) ∘ w) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin (d-r)⊕Fin r)=finrank ℂ (span ℂ (Set.range (nativeBasicLift0203 (K:=ℂ) (B:=B) (E:=E) ∘ w)))
  rw [hd,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  exact Nat.sub_add_cancel hr


variable {a b R : ℕ} {B Q T OC EC : Fin a → Type} {IZ I J₀ J : Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
  [Fintype IZ] [Fintype I] [Fintype J₀] [DecidableEq J₀] [Fintype J] [DecidableEq J]

local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "CR" => (Σ u : Fin a,Fin b × Fin (M u))
local notation "CN" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

omit [Fintype I] [Fintype J₀] [DecidableEq J₀] in
/-- An actual strict short H₀ witness in the one original mixed polynomial
chart, for the six-distinct placement with marked primary, starless
secondary and unpointed receiver. Does not assume the native rank or
any abstract active-owner/admission predicate. -/
theorem x2_actual_both_starless_collision_slots_allg1225
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (idx : Fin 6→Fin a) (hFirst : Function.Injective (idx ∘ Fin.castSucc : Fin 5→Fin a))
    (t : Fin 3) (hCollision : idx 5=idx (Fin.castLE (by decide : 3≤6) t))
    (hijN : finRotate a (idx 0)=idx 1) (hjO : (G.trans (finRotate a)) (idx 0)=idx 3)
    (hiN : finRotate a (idx 1)=idx 2) (hiO : (G.trans (finRotate a)) (idx 1)=idx 4)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (actualP : Fin a) (_hgp₀ : idx 3 ≠ actualP) (_hip₀ : idx 1 ≠ actualP) (_hjp₀ : idx 0 ≠ actualP)
    (hD : ∀u,2≤M u+M (finRotate a u)-b)
    (hDout : ∀u,M u+M (finRotate a u)-b < b-M ((G.trans (finRotate a)) u))
    (d r : Fin a→ℕ) (m : ℕ) (hr : r (idx 1)≤d (idx 1))
    (hRj : r (idx 0)=d (idx 0)) (hRg : r (idx 3)≤d (idx 3))
    [IsEmpty (T (idx 0))]
    (hRi : r (idx 1)=d (idx 1)) [IsEmpty (T (idx 1))] (star : ∀u,Option (Q u⊕T u))
    (hsI : star (idx 1)=none) (hsJ : star (idx 0)=none) (hNoneG : star (idx 3)=none → r (idx 3)=d (idx 3))
    (hbud : 2*d (idx 1)-r (idx 1)≤Fintype.card (B (idx 1)))
    (hgt : d (idx 1)<Fintype.card (B (idx 1)))
    (hcap : d (idx 1)+m≤Fintype.card (F (idx 1))) (hsmall : d (idx 1)-r (idx 1)≤m)
    (routine : Q (idx 1)→J→ℂ) (basicSecondary : B (idx 0)→J→ℂ)
    (Ui Ug : Submodule ℂ (Fin b→ℂ)) (P : (Fin b→ℂ)→ₗ[ℂ](IZ→ℂ))
    (hPU : P.ker=Ug) (hPui : Function.Surjective (P.comp Ui.subtype))
    (hUi : finrank ℂ Ui=finrank ℂ (F (idx 1)→ℂ))
    (hK : 1+d (idx 1)≤finrank ℂ (IZ→ℂ))
    (hShort : Fintype.card (B (idx 1))+Fintype.card (T (idx 1))+
      Fintype.card (Q (idx 0)⊕T (idx 0))≤Fintype.card J)
    (hW : d (idx 1)≤M (idx 2)) (hN : m≤M (idx 4))
    (hNextDim : M (idx 2)=d (idx 1)+(finrank ℂ (Fin b→ℂ)-finrank ℂ Ui))
    (hOutDim : M (idx 4)=m+(finrank ℂ (Fin b→ℂ)-finrank ℂ Ui))
    (hPos : finrank ℂ Ug<finrank ℂ Ui→d (idx 1)-r (idx 1)<m)
    (hjCard : Fintype.card (F (idx 0))=M (idx 0))
    (hDi : finrank ℂ Ui=M (idx 1)) (hDg : finrank ℂ Ug=M (idx 3))
    (hRoom : d (idx 0)+1≤finrank ℂ (IZ→ℂ))
    (hKj : finrank ℂ (IZ→ℂ)≤finrank ℂ (F (idx 0)→ℂ))
    (hDj : d (idx 0)=M (idx 0)+M (idx 1)-b) :
    let i := idx 1
    let j := idx 0
    let g := idx 3
    let p := actualP
    let W := fun u => Fin (d u-r u) ⊕ Fin (r u)
    let WP := fun u => Fin (d u-r u)
    let WC := fun u => Fin (r u)
    let V₁ := fun u => CN (M u) (M (finRotate a u))
    let V₂ := fun u => CN (M u) (M ((G.trans (finRotate a)) u))
    let _V₃ := fun u => Fin (M u)
    ∀ (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
      (SY : YTopSplit0203 ℂ B Q T g (Fin b) I) (_eZ : J₀ ≃ (F g ⊕ F p) ⊕ J)
      (Jref : (F g→ℂ)→ₗ[ℂ](Fin b→ℂ)),
    Jref.range=Ug → Function.Bijective (frameTop0203 SY Jref) →
    (Fintype.card (WP i)+Fintype.card (OC i)=m) →
    (Fintype.card (OC j)+Fintype.card IZ=Fintype.card (F j)) →
    (2*d g-r g≤Fintype.card (B g)) →
    (d g<Fintype.card (B g)) →
    (Fintype.card (W g)=M g+M (idx 4)-b) →
    (Fintype.card (WP g⊕OC g)=M g+M (idx 5)-b) →
    (M g=Fintype.card (F g)) →
    ∀ (v : W j→B j→ℂ), LinearIndependent ℂ v →
      let O (u : Fin a) := x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) u
      let NN (u : Fin a) : Matrix (Fin b) (V₁ u) (MvPolynomial CR ℂ) :=
        cotypeUniversalIntersection1352 (O u) (O (finRotate a u))
      let OO (u : Fin a) : Matrix (Fin b) (V₂ u) (MvPolynomial CR ℂ) :=
        cotypeUniversalIntersection1352 (O u) (O ((G.trans (finRotate a)) u))
      Nonempty (CollisionThreeSlotWitness1225 (J:=J) (J₀:=J₀) (WC:=WC) star e NN OO O g i j
        (x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)) (fun _=>0) SY P) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  intro i j g p W WP WC V₁ V₂ _V₃ e SY _eZ Jref hJref hTopRef hOCi hOCj hBasicG hGtG hAG hOG hCardG v hv O NN OO
  let sl := x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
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
  have hUCard : Fintype.card (W j)=M j+M i-b := by
    simp only [W,Fintype.card_sum,Fintype.card_fin]
    have hdj := hRj
    change r j=d j at hdj
    rw [hdj,Nat.sub_self,zero_add]
    exact hDj
  have hUroom : Fintype.card (W j)+1≤finrank ℂ (IZ→ℂ) := by
    simp only [W,Fintype.card_sum,Fintype.card_fin]
    have h : r j=d j := hRj
    rw [h,Nat.sub_self,zero_add]
    exact hRoom
  have hBdim : finrank ℂ (Fin b→ℂ)=b := by simp [Module.finrank_fintype_fun_eq_card]
  have hMcap (u : Fin a) : M u≤b := by
    obtain ⟨v,hv⟩ := (G.trans (finRotate a)).surjective u
    have h := hDout v
    rw [hv] at h
    omega
  have hNextDim' : M (idx 2)=d i+(b-M i) := by
    simpa only [hBdim,hDi] using hNextDim
  have hOutDim' : M (idx 4)=m+(b-M i) := by
    simpa only [hBdim,hDi] using hOutDim
  have hBal2 := balanced_owner_bounds100 ha (R:=R) (idx 2)
  have hBal4 := balanced_owner_bounds100 ha (R:=R) (idx 4)
  have hRankN : m≤finrank ℂ (IZ→ℂ) := by
    omega
  have hDpos : 0<d i := by
    have hh := hD (idx 1)
    rw [hiN] at hh
    have hh' := hMcap (idx 1)
    omega
  have hTargetDim : (![finrank ℂ (F j→ℂ),finrank ℂ Ui,M (idx 2)] : Fin 3→ℕ) t=M (idx 5) := by
    rw [hCollision,Module.finrank_fintype_fun_eq_card,hjCard,hDi]
    fin_cases t <;> rfl
  have hBud : m+(finrank ℂ Ug+(![finrank ℂ (F j→ℂ),finrank ℂ Ui,M (idx 2)] : Fin 3→ℕ) t-finrank ℂ (Fin b→ℂ))≤finrank ℂ Ui := by
    rw [hTargetDim,hDg,hBdim,hDi]
    have hDo := hDout (idx 3)
    rw [hgN,hgO] at hDo
    have h5 := hD (idx 3)
    rw [hgN] at h5
    exact x2_starless_collision_budget1302 b (M i) (M g) (M (idx 4)) (M (idx 5)) m
      hOutDim' (hMcap i) (hMcap (idx 4)) h5 hDo
  obtain ⟨phys⟩ :=
    x2_starless_collision_physical_record1302 (R:=R) ha G idx hFirst t hCollision hgN.symm hgO.symm hD hDout
      (d i) (r i) m (M (idx 2)) (M (idx 4)) hr hDpos hbud hgt hcap hsmall
      (sl i) 0 1 (hs i) (fun l=>hz i _) (by norm_num)
      routine basicSecondary Ui Ug P hPU hPui hUi hK hShort hW hN hNextDim hOutDim hPos hRankN hBud
      (sl j) (sl j) 0 v (fun _ : WC j=>0) hv (fun l=>hz j _) hUroom hKj
      hjCard hDi rfl hDg rfl hUCard
  let Jp := phys.Jp
  let Jj := phys.Jj
  let Di := phys.Di
  let z' := phys.z'
  let Next := phys.Next
  let Out := phys.Out
  let N := phys.N
  have hJpRange := phys.hJpRange
  have hWd := phys.hWi
  have hNm := phys.hN
  have hSN := phys.hSN
  have hNW := phys.hNW
  have hOD := phys.hOutDim
  have hNextKer := phys.hNextKer
  have hOutKer := phys.hOutKer
  have hUiNext := phys.hUiNext
  have hOutUi := phys.hOutUi
  have hOutUg := phys.hOutUg
  have hYi := phys.hYi
  have hSi := phys.hSi
  have hVi := phys.hVi
  have hY := phys.hYj
  have hJUi := phys.hJjUi
  have hJUg := phys.hJjUg
  have hJNext := phys.hJNext
  have hJOut := phys.hJOut
  have hJW := phys.hJW
  have hH₀ := phys.hH0
  let x := phys.x
  let GO := phys.GO
  have hx := phys.hx
  have hxGO := phys.hxGO
  have hGOU := phys.hGOU
  have hGOD := phys.hGOD
  have hGDis := phys.hGDis
  let Ri : LiteralDonor0134 ℂ (B i) (Q i⊕T i) (Fin b) J₀ :=
    ⟨sl i,sl i,Jp ∘ Pi.basisFun ℂ (F i),fun _=>0⟩
  have hRiM : (show Matrix (Fin b) (F i) ℂ from fun row l=>Ri.y l row).mulVecLin=Jp := by
    have hA : (show Matrix (Fin b) (F i) ℂ from fun row l=>Ri.y l row)=LinearMap.toMatrix' Jp := by
      ext row l
      simp [Ri,LinearMap.toMatrix'_apply,Pi.basisFun_apply]
    rw [hA]
    exact Matrix.toLin'_toMatrix' Jp
  let w := phys.w
  have hOutSize : Fintype.card (Fin (d i-r i))+Fintype.card (OC i)=finrank ℂ N :=
    hOCi.trans hNm.symm
  let Urow (u : Fin a) : Submodule ℂ (Fin b→ℂ) := ((O u).map (eval x)).mulVecLin.range
  have hxJ : Urow j=Jj.range := hx 0
  have hxI : Urow i=Ui := hx 1
  have hxG : Urow g=Ug := hx 3
  have hFar : Urow ((G.trans (finRotate a)) i) = Out := (congrArg Urow hiO).trans (hx 4)
  have hNear : Urow (finRotate a i) = Next := (congrArg Urow hiN).trans (hx 2)
  have hiNspan : Urow i ⊔ Urow (finRotate a i)=⊤ := by rw [hxI,hNear]; exact hUiNext
  have hiOspan : Urow i ⊔ Urow ((G.trans (finRotate a)) i)=⊤ := by
    rw [hxI,hFar,sup_comm]; exact hOutUi
  have hiR : (show Matrix (Fin b) (F i) ℂ from fun row l=>Ri.y l row).mulVecLin.range≤Urow i := by
    rw [hRiM,hJpRange,hxI]
  let _ : IsEmpty (WP i) := by
    change IsEmpty (Fin (d i-r i))
    rw [hRi,Nat.sub_self]
    infer_instance
  let lift := nativeBasicLift0203 (K:=ℂ) (B:=B i) (E:=Q i⊕T i)
  let Wi := span ℂ (Set.range (lift ∘ w))
  have hLI : LinearIndependent ℂ (lift ∘ w) :=
    starless_lift_independent0853 (d i) (r i) hr w hWd
  obtain ⟨vi,hviY,hviS,hviD,_,hviW,hviWP,_,hviA⟩ :=
    x2_active_starless_owner_slots2253 (C:=WC i) (O i) (O (finRotate a i))
      (O ((G.trans (finRotate a)) i)) x Ri w (fun l : WP i=>w (.inl l))
      (fun l : WC i=>w (.inr l)) 0 (e i) Wi N hOutSize
      (fun l=>subset_span ⟨l,rfl⟩) hLI hNW.symm (fun l=>subset_span ⟨.inr l,rfl⟩)
      hiNspan hiOspan hiR
      (by
        change ((Urow (finRotate a i)).mkQ.comp (show Matrix (Fin b) (F i) ℂ from fun row l=>Ri.y l row).mulVecLin).ker=_
        rw [hNear,hRiM]; exact hNextKer)
      (by
        change ((Urow ((G.trans (finRotate a)) i)).mkQ.comp (show Matrix (Fin b) (F i) ℂ from fun row l=>Ri.y l row).mulVecLin).ker=_
        rw [hFar,hRiM]; exact hOutKer)
  let _ : IsEmpty (WP j) := by
    change IsEmpty (Fin (d j-r j))
    rw [hRj,Nat.sub_self]
    infer_instance

  have hN_j : Urow (finRotate a j)=Ui := (congrArg Urow hijN).trans hxI
  have hO_j : Urow ((G.trans (finRotate a)) j)=Ug := (congrArg Urow hjO).trans hxG
  obtain ⟨vj,hvjY,hvjS,hvjD,_,hvjW,_,hvjWC,hvjA⟩ :=
    x2_actual_emptyWP_j_slots0225 (J₀:=J₀) (C:=WC j)
      (O j) (O (finRotate a j)) (O ((G.trans (finRotate a)) j))
      x Jj P Ui v hv (sl j) (sl j) (fun _=>0) 0 (e j) hOCj hY hJUi
      (hPU.symm ▸ hJUg) hxJ hN_j (hO_j.trans hPU.symm) hJNext hJOut hJW
  have hN_g : Urow (finRotate a g)=Out := (congrArg Urow hgN).trans (hx 4)
  have hO_g : Urow ((G.trans (finRotate a)) g)=GO := (congrArg Urow hgO).trans hxGO
  have hgNspan : Urow g ⊔ Urow (finRotate a g)=⊤ := by rw [hxG,hN_g,sup_comm]; exact hOutUg
  have hgOspan : Urow g ⊔ Urow ((G.trans (finRotate a)) g)=⊤ := by rw [hxG,hO_g,sup_comm]; exact hGOU
  have hgDis : Disjoint (Urow g ⊓ Urow (finRotate a g)) (Urow g ⊓ Urow ((G.trans (finRotate a)) g)) := by
    rw [hxG,hN_g,hO_g]; exact hGDis
  have hgA : Fintype.card (W g)=finrank ℂ (Urow g)+finrank ℂ (Urow (finRotate a g))-finrank ℂ (Fin b→ℂ) := by
    rw [hxG,hN_g,hDg,hOD,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    exact hAG
  have hgO' : Fintype.card (WP g⊕OC g)=finrank ℂ (Urow g)+finrank ℂ (Urow ((G.trans (finRotate a)) g))-finrank ℂ (Fin b→ℂ) := by
    rw [hxG,hO_g,hDg,hGOD,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    exact hOG
  have hgCard : finrank ℂ (Urow g)=Fintype.card (F g) := by rw [hxG,hDg]; exact hCardG
  obtain ⟨vg,hvgI,hvgR,hvgS,hvgA⟩ :=
    x2_collision_target_allg1225 (K:=ℂ) (B:=B g) (T:=Q g⊕T g)
      (J:=J₀) (U:=OC g) (E:=EC g) (N:=Fin b) (V₃:=Fin (M g))
      (V₁:=Fin (M (finRotate a g))) (V₂:=Fin (M ((G.trans (finRotate a)) g))) (Ω:=CR)
      (d g) (r g) hRg hBasicG hGtG
      (sl g) (sl g) (fun _=>0) 0 (star g) hNoneG (hs g) (fun l=>hz g _) (fun l=>Ne.symm (hz g _))
      (e g) (O g) (O (finRotate a g)) (O ((G.trans (finRotate a)) g)) x
      hgNspan hgOspan hgDis hgA hgO' hgCard
  let Jg := (cotypeMixedOwnerFrame2253 vg (star g) (e g)
      ((NN g).map (eval x)) ((OO g).map (eval x)) ((O g).map (eval x))).mulVecLin
  have hJgI : Function.Injective Jg := hvgI
  have hJgR : Jg.range=Ug := hvgR.trans hxG
  have hPonto : Function.Surjective P := by
    intro y
    obtain ⟨z,h⟩ := hPui y
    exact ⟨z,h⟩
  obtain ⟨hTopG,_,_⟩ := x2_same_receiver_top_and_quot2159 SY Jref Jg hTopRef hJgI
    (hJref.trans hJgR.symm) P hPonto (hPU.trans hJref.symm)
  have hij : i≠j := fun h=>(by decide : (1 : Fin 5)≠0) (hFirst h)
  have hig : i≠g := fun h=>(by decide : (1 : Fin 5)≠3) (hFirst h)
  have hjg : j≠g := fun h=>(by decide : (0 : Fin 5)≠3) (hFirst h)
  let Dj : LiteralDonor0134 ℂ (B j) (Q j⊕T j) IZ J :=
    ⟨sl j,sl j,(P.comp Jj)∘ownerCoordinate0453,z'⟩
  let Zu (u : Fin a) : F u→J→ℂ :=
    if h : u=i then h.symm ▸ Di.z else if h : u=j then h.symm ▸ Dj.z else fun _=>0
  have hZi : Zu i=Di.z := by simp [Zu]
  have hZj : Zu j=Dj.z := by simp [Zu,hij.symm]
  have hcoord : (ownerCoordinate0453 (k:=ℂ) : F j→F j→ℂ)=Pi.basisFun ℂ (F j) := by
    funext l c
    by_cases h : c=l <;> simp [ownerCoordinate0453,Pi.basisFun_apply,h]
  have hcoordI : (literalCoordinate0330 (k:=ℂ) : F i→F i→ℂ)=Pi.basisFun ℂ (F i) := by
    funext l c
    simp [literalCoordinate0330,Pi.basisFun_apply]
  have hhI (l : F i) (row : Fin b) :
      cotypeMixedOwnerFrame2253 vi (star i) (e i) ((NN i).map (eval x)) ((OO i).map (eval x))
        ((O i).map (eval x)) row l = Ri.y l row := by
    rw [hsI]
    exact hviY l row
  have hhJ (l : F j) (row : Fin b) :
      cotypeMixedOwnerFrame2253 vj (star j) (e j) ((NN j).map (eval x)) ((OO j).map (eval x))
        ((O j).map (eval x)) row l = (Jj ∘ Pi.basisFun ℂ (F j)) l row := by
    rw [hsJ]
    exact hvjY l row
  refine ⟨⟨x,vi,vj,vg,Di,Dj,Zu,hZi,hZj,hviS,hvjS,hvgS,hviA,hvjA,hvgA,hTopG,
    (hPU.trans hJgR.symm),((funext hviS).trans hSi.symm),((funext hviD).trans hVi.symm),?_,
    (funext hvjS),(funext hvjD),?_,?_⟩⟩
  · rw [funext (fun l=>funext (hhI l)),hYi,hcoordI]
    rfl
  · rw [funext (fun l=>funext (hhJ l))]
    change P ∘ (Jj ∘ Pi.basisFun ℂ (F j)) = (P.comp Jj) ∘ ownerCoordinate0453
    rw [hcoord]
    rfl
  · change finrank ℂ (span ℂ (Set.range (literalCoreColumn0134 Di Dj
        (fun (l : W i) (c : B i)=>vi (.w c l))
        (fun (l : WP i) (c : B i)=>∑ t : W i,vi (.w c t)*vi (.wp t l))
        (vj .anchor) (fun (l : W j) (c : B j)=>vj (.w c l))
        (fun (l : WC j) (c : B j)=>∑ t : W j,vj (.w c t)*vj (.wc t l))))) = _
    have hwi : (fun (l : W i) (c : B i)=>vi (.w c l))=w := funext fun l=>funext (hviW l)
    have hwpi : (fun (l : WP i) (c : B i)=>∑ t : W i,vi (.w c t)*vi (.wp t l)) =
        (fun l=>w (.inl l)) := funext fun l=>funext (hviWP l)
    have hwj : (fun (l : W j) (c : B j)=>vj (.w c l))=v := funext fun l=>funext (hvjW l)
    have hwcj : (fun (l : WC j) (c : B j)=>∑ t : W j,vj (.w c t)*vj (.wc t l)) =
        (fun _=>0) := funext fun l=>funext (hvjWC l)
    rw [hwi,hwpi,hvjA,hwj,hwcj]
    simpa only [coreMark0134,Fintype.card_sum] using hH₀

#print axioms x2_actual_both_starless_collision_slots_allg1225
end RectangularH3.X2
