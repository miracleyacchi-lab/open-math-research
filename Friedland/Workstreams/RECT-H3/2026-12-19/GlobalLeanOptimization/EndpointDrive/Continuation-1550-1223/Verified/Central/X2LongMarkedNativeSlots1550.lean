import X2CollisionThreeSlotConsumer1225
import X2LongMarkedPhysicalStruct1550


import X2ActualMarkedJSlots0411
import X2PaperAmbientReceiver0225
import Mathlib.Tactic.FinCases
import X2ShortH0ThreeSlotsSameRaw0450
import X2AnchoredMarkedISlots0143
import X2CollisionTargetAllG1225
import X2SameReceiverTop2159
import X2InitialOwnerSlopes1818

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1
open RectangularH3.EarlyTransport46
open scoped BigOperators

variable {a b R ell : ℕ} {pc qc ec : Fin a→ℕ} {OC EC : Fin a→Type} {J₀ : Type}
  [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
local notation "BLab" => (fun u=>Fin (pc u))
local notation "QLab" => (fun u=>Fin (qc u))
local notation "TLab" => (fun u=>Fin (ec u))
local notation "JLab" => Fin ell

local notation "F" => Site0203 BLab QLab TLab
local notation "M" => balancedOwner100 a R
local notation "SL" => x2InitialOwnerSlope1818 (B:=BLab) (Q:=QLab) (T:=TLab)
local notation "CR" => (Σ u : Fin a,Fin b × Fin (M u))
local notation "CN" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

/-- Consume actual long physical fields on the original noncolliding
six-label ambient. The raw slot chart is the SAME one as the accepted
short consumer; only the actual primary slope/velocity data are now
arbitrary and retained, not forced to equal the old short slope table. -/
theorem x2_long_marked_native_slots1550
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (idx : Fin 6 ↪ Fin a)
    (hijN : finRotate a (idx 0)=idx 1) (hjO : (G.trans (finRotate a)) (idx 0)=idx 3)
    (hiN : finRotate a (idx 1)=idx 2) (hiO : (G.trans (finRotate a)) (idx 1)=idx 4)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (p : Fin a) (_hp : finRotate a p=idx 3) (_hgp : idx 3≠p) (_hip : idx 1≠p) (_hjp : idx 0≠p)
    (hD : ∀u,2≤M u+M (finRotate a u)-b)
    (hDout : ∀u,M u+M (finRotate a u)-b < b-M ((G.trans (finRotate a)) u))
    (d r : Fin a→ℕ) (m : ℕ) (hr : r (idx 1)≤d (idx 1))
    (hrj : r (idx 0)≤d (idx 0)) (hRg : r (idx 3)≤d (idx 3))
    
    (starI : TLab (idx 1)) (starJ : TLab (idx 0)) (star : ∀u,Option (QLab u⊕TLab u))
    (hsI : star (idx 1)=some (.inr starI)) (hsJ : star (idx 0)=some (.inr starJ)) (hNoneG : star (idx 3)=none → r (idx 3)=d (idx 3))
    (Ui Ug : Submodule ℂ (Fin b→ℂ)) (P : (Fin b→ℂ)→ₗ[ℂ](Fin (b-M (idx 3))→ℂ))
    (hPU : P.ker=Ug)
    (hjCard : Fintype.card (F (idx 0))=M (idx 0))
    (hDi : finrank ℂ Ui=M (idx 1)) (hDg : finrank ℂ Ug=M (idx 3))
    (phys : LongMarkedPhysical1550 (pc (idx 1)) (qc (idx 1)) (ec (idx 1))
      (pc (idx 0)) (qc (idx 0)) (ec (idx 0)) ell (b-M (idx 3))
      (d (idx 1)) (r (idx 1)) (d (idx 0)) (r (idx 0)) m (M (idx 2)) (M (idx 4))
      Ui Ug P starJ) :
    let i := idx 1
    let j := idx 0
    let g := idx 3
    let W := fun u => Fin (d u-r u) ⊕ Fin (r u)
    let WP := fun u => Fin (d u-r u)
    let WC := fun u => Fin (r u)
    let V₁ := fun u => CN (M u) (M (finRotate a u))
    let V₂ := fun u => CN (M u) (M ((G.trans (finRotate a)) u))
    let _V₃ := fun u => Fin (M u)
    ∀ (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
      (SY : YTopSplit0203 ℂ BLab QLab TLab g (Fin b) (Fin (b-M g))) (_eZ : J₀ ≃ (F g ⊕ F p) ⊕ JLab)
      (Jref : (F g→ℂ)→ₗ[ℂ](Fin b→ℂ)),
    Jref.range=Ug → Function.Bijective (frameTop0203 SY Jref) →
    (Fintype.card (WP i)+Fintype.card (OC i)=m) →
    (Fintype.card (WP j)+Fintype.card (OC j)+(b-M g)=Fintype.card (F j)) →
    (2*d g-r g≤Fintype.card (BLab g)) → (d g<Fintype.card (BLab g)) →
    (Fintype.card (W g)=M g+M (idx 4)-b) →
    (Fintype.card (WP g⊕OC g)=M g+M (idx 5)-b) →
    (M g=Fintype.card (F g)) →
      let O (u : Fin a) := x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) u
      let NN (u : Fin a) : Matrix (Fin b) (V₁ u) (MvPolynomial CR ℂ) :=
        cotypeUniversalIntersection1352 (O u) (O (finRotate a u))
      let OO (u : Fin a) : Matrix (Fin b) (V₂ u) (MvPolynomial CR ℂ) :=
        cotypeUniversalIntersection1352 (O u) (O ((G.trans (finRotate a)) u))
      ∃ (sl : ∀u,F u→ℂ) (anchor : Fin a→ℂ),
        (∀u,Function.Injective (sl u)) ∧
        (∀u (l : BLab u),sl u (.inl l)≠anchor u) ∧
        (∀u (l : TLab u),sl u (.inr (.inr l))≠anchor u) ∧
        ∃ D : CollisionThreeSlotWitness1225 (J:=JLab) (J₀:=J₀) (WC:=WC) star e NN OO O g i j sl anchor SY P,
          D.Dj.y=(P.comp phys.Fj)∘ownerCoordinate0453 := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  intro i j g W WP WC V₁ V₂ _V₃ e SY _eZ Jref hJref hTopRef hOCi hOCj hBasicG hGtG hAG hOG hCardG O NN OO
  let init := x2InitialOwnerSlope1818 (B:=BLab) (Q:=QLab) (T:=TLab)
  have hs0 (u : Fin a) : Function.Injective (init u) := by
    intro l l' hl
    have he : (Fintype.equivFin (F u) l).val+1=(Fintype.equivFin (F u) l').val+1 :=
      Nat.cast_injective hl
    exact (Fintype.equivFin (F u)).injective (Fin.ext (Nat.add_right_cancel he))
  have hz (u : Fin a) (l : F u) : init u l≠0 := by
    intro h
    have he : (Fintype.equivFin (F u) l).val+1=0 :=
      Nat.cast_injective (R:=ℂ) (h.trans Nat.cast_zero.symm)
    omega
  have hij : i≠j := fun h=>(by decide : (1 : Fin 6)≠0) (idx.injective h)
  have hig : i≠g := fun h=>(by decide : (1 : Fin 6)≠3) (idx.injective h)
  have hjg : j≠g := fun h=>(by decide : (0 : Fin 6)≠3) (idx.injective h)
  let sl (u : Fin a) : F u→ℂ :=
    if h : u=i then h.symm ▸ phys.Di.slope else
    if h : u=j then h.symm ▸ phys.Dj.slope else init u
  let anchor (u : Fin a) : ℂ := if u=i then phys.s0 else if u=j then phys.a0 else 0
  have hSli : sl i=phys.Di.slope := by simp [sl]
  have hSlj : sl j=phys.Dj.slope := by simp [sl,hij.symm]
  have hSlg : sl g=init g := by simp [sl,hig.symm,hjg.symm]
  have hAi : anchor i=phys.s0 := by simp [anchor]
  have hAj : anchor j=phys.a0 := by simp [anchor,hij.symm]
  have hAg' : anchor g=0 := by simp [anchor,hig.symm,hjg.symm]
  have hs (u : Fin a) : Function.Injective (sl u) := by
    by_cases hi : u=i
    · subst u; rw [hSli];exact phys.hSi
    by_cases hj : u=j
    · subst u; rw [hSlj];exact phys.hSj
    simpa only [sl,dif_neg hi,dif_neg hj] using hs0 u
  have hAall (u : Fin a) (l : F u) : sl u l≠anchor u := by
    by_cases hi : u=i
    · subst u; rw [hSli,hAi];exact phys.hNZi _
    by_cases hj : u=j
    · subst u; rw [hSlj,hAj];exact phys.hNZj _
    simpa only [sl,anchor,dif_neg hi,dif_neg hj,if_neg hi,if_neg hj] using hz u l
  let Jp := Ui.subtype.comp phys.Fi.toLinearMap
  have hJpRange : Jp.range=Ui := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact (phys.Fi u).2
    · intro hx
      exact ⟨phys.Fi.symm ⟨x,hx⟩,congrArg Subtype.val (phys.Fi.apply_symm_apply ⟨x,hx⟩)⟩
  let N := (phys.Out.mkQ.comp Jp).ker
  let X : Fin 5→Submodule ℂ (Fin b→ℂ) :=
    ![phys.Fj.range,Ui,phys.Next,Ug,phys.Out]
  have hJdim : finrank ℂ phys.Fj.range=M j := by
    rw [LinearMap.finrank_range_of_inj phys.hJjI,Module.finrank_fintype_fun_eq_card]
    exact hjCard
  have hX (u : Fin 5) : finrank ℂ (X u)=M (idx u.castSucc) := by
    fin_cases u
    · exact hJdim
    · exact hDi
    · exact phys.hNextDim
    · exact hDg
    · exact phys.hOutDim
  obtain ⟨x,GO,hx,hxGO,hGOU,hGOD,hGDis⟩ :=
    x2_paper_ambient_receiver0225 ha (R:=R) G idx hgN.symm hgO.symm X phys.hOutUg hD hDout hX
  have hxJ : ((O j).map (eval x)).mulVecLin.range=phys.Fj.range := hx 0
  have hxI : ((O i).map (eval x)).mulVecLin.range=Ui := hx 1
  have hxN : ((O (idx 2)).map (eval x)).mulVecLin.range=phys.Next := hx 2
  have hxG : ((O g).map (eval x)).mulVecLin.range=Ug := hx 3
  have hxF : ((O (idx 4)).map (eval x)).mulVecLin.range=phys.Out := hx 4
  let Next := phys.Next
  let Out := phys.Out
  let Jj := phys.Fj
  let Di := phys.Di
  let z' := phys.Dj.z
  let w := phys.w
  let v := phys.v
  have hUiNext := phys.hUiNext
  have hOutUi := phys.hOutUi
  have hOutUg := phys.hOutUg
  have hOD := phys.hOutDim
  have hWd := phys.hWi
  have hNm := phys.hN
  have hSN : (span ℂ (Set.range (nativeBasicLift0203 (K:=ℂ) (B:=BLab i) (E:=QLab i⊕TLab i) ∘
      w ∘ (Sum.inl : WP i→W i)))).map
      (coordinateDiagonal (slopeDiagonal0113 Di.slope (Di.slope (.inr (.inr starI)))))≤N := by
    rw [phys.hStar starI]
    exact phys.hSN
  have hNW := phys.hNW
  have hNextKer := phys.hNextKer
  have hOutKer : (Out.mkQ.comp Jp).ker=N := rfl
  have hYi := phys.hYi
  have hv := phys.hV
  have hY := phys.hYj
  have hJUi := phys.hJjUi
  have hJUg := phys.hJjUg
  have hJNext := phys.hJNext
  have hJOut : (P.ker.mkQ.comp Jj).ker=(P.comp Jj).ker := by
    ext y
    change P.ker.mkQ (Jj y)=0 ↔ P (Jj y)=0
    exact Submodule.Quotient.mk_eq_zero P.ker
  have hJW := phys.hJW
  have hJS := phys.hJS
  have hH₀ := phys.hH0
  let Ri : LiteralDonor0134 ℂ (BLab i) (QLab i⊕TLab i) (Fin b) J₀ :=
    ⟨Di.slope,Di.speed,Jp ∘ Pi.basisFun ℂ (F i),fun _=>0⟩
  have hRiM : (show Matrix (Fin b) (F i) ℂ from fun row l=>Ri.y l row).mulVecLin=Jp := by
    have hA : (show Matrix (Fin b) (F i) ℂ from fun row l=>Ri.y l row)=LinearMap.toMatrix' Jp := by
      ext row l
      simp [Ri,LinearMap.toMatrix'_apply,Pi.basisFun_apply]
    rw [hA]
    exact Matrix.toLin'_toMatrix' Jp
  have hOutSize : Fintype.card (Fin (d i-r i))+Fintype.card (OC i)=finrank ℂ N :=
    hOCi.trans hNm.symm
  let Urow (u : Fin a) : Submodule ℂ (Fin b→ℂ) := ((O u).map (eval x)).mulVecLin.range
  change Urow i=Ui at hxI
  change Urow j=Jj.range at hxJ
  change Urow (idx 2)=Next at hxN
  change Urow g=Ug at hxG
  change Urow (idx 4)=Out at hxF
  change Urow (idx 5)=GO at hxGO
  have hFar : Urow ((G.trans (finRotate a)) i) = Out := (congrArg Urow hiO).trans hxF
  have hNear : Urow (finRotate a i) = Next := (congrArg Urow hiN).trans hxN
  have hiNspan : Urow i ⊔ Urow (finRotate a i)=⊤ := by rw [hxI,hNear]; exact hUiNext
  have hiOspan : Urow i ⊔ Urow ((G.trans (finRotate a)) i)=⊤ := by
    rw [hxI,hFar,sup_comm]; exact hOutUi
  have hiR : (show Matrix (Fin b) (F i) ℂ from fun row l=>Ri.y l row).mulVecLin.range≤Urow i := by
    rw [hRiM,hJpRange,hxI]
  obtain ⟨vi,hviY,hviS,hviD,_,hviW,hviWP,_,hviA⟩ :=
    x2_anchored_marked_i_slots0143 (O i) (O (finRotate a i)) (O ((G.trans (finRotate a)) i))
      x Ri (d i) (r i) hr w phys.hSi phys.s0 (.inr starI) (e i) N hOutSize hWd hSN hNW
      hiNspan hiOspan hiR
      (by
        change ((Urow (finRotate a i)).mkQ.comp (show Matrix (Fin b) (F i) ℂ from fun row l=>Ri.y l row).mulVecLin).ker=_
        rw [hNear,hRiM]; exact hNextKer)
      (by
        change ((Urow ((G.trans (finRotate a)) i)).mkQ.comp (show Matrix (Fin b) (F i) ℂ from fun row l=>Ri.y l row).mulVecLin).ker=_
        rw [hFar,hRiM])
  have hN_j : Urow (finRotate a j)=Ui := (congrArg Urow hijN).trans hxI
  have hO_j : Urow ((G.trans (finRotate a)) j)=Ug := (congrArg Urow hjO).trans hxG
  obtain ⟨vj,hvjY,hvjS,hvjD,_,hvjW,hvjWP,hvjWC,hvjA⟩ :=
    x2_actual_marked_j_slots0411 (J₀:=J₀)
      (O j) (O (finRotate a j)) (O ((G.trans (finRotate a)) j))
      x Jj P Ui (d j) (r j) hrj v hv phys.Dj.slope phys.Dj.speed (fun _=>0) phys.hSj phys.a0 starJ (e j)
      (by
        change Fintype.card (Fin (d j-r j))+Fintype.card (OC j)+(b-M g)=Fintype.card (F j) at hOCj
        simpa only [Fintype.card_fin] using hOCj) hY hJUi (hPU.symm ▸ hJUg) hxJ hN_j (hO_j.trans hPU.symm)
      hJNext hJOut hJW hJS
  have hN_g : Urow (finRotate a g)=Out := (congrArg Urow hgN).trans hxF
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
    x2_collision_target_allg1225 (K:=ℂ) (B:=BLab g) (T:=QLab g⊕TLab g)
      (J:=J₀) (U:=OC g) (E:=EC g) (N:=Fin b) (V₃:=Fin (M g))
      (V₁:=Fin (M (finRotate a g))) (V₂:=Fin (M ((G.trans (finRotate a)) g))) (Ω:=CR)
      (d g) (r g) hRg hBasicG hGtG
      (sl g) (sl g) (fun _=>0) 0 (star g) hNoneG (hs g)
      (fun l=>by rw [hSlg];exact hz g _) (fun l=>by rw [hSlg];exact Ne.symm (hz g _))
      (e g) (O g) (O (finRotate a g)) (O ((G.trans (finRotate a)) g)) x
      hgNspan hgOspan hgDis hgA hgO' hgCard
  let Jg := (cotypeMixedOwnerFrame2253 vg (star g) (e g)
      ((NN g).map (eval x)) ((OO g).map (eval x)) ((O g).map (eval x))).mulVecLin
  have hJgI : Function.Injective Jg := hvgI
  have hJgR : Jg.range=Ug := hvgR.trans hxG
  have hPonto : Function.Surjective P := by
    intro y
    obtain ⟨z,h⟩ := hY y
    exact ⟨Jj z,h⟩
  obtain ⟨hTopG,_,_⟩ := x2_same_receiver_top_and_quot2159 SY Jref Jg hTopRef hJgI
    (hJref.trans hJgR.symm) P hPonto (hPU.trans hJref.symm)
  let Dj := phys.Dj
  let Zu (u : Fin a) : F u→JLab→ℂ :=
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
  refine ⟨sl,anchor,hs,(fun u l=>hAall u (.inl l)),(fun u l=>hAall u (.inr (.inr l))),?_⟩
  refine ⟨⟨x,vi,vj,vg,Di,Dj,Zu,hZi,hZj,
    (fun l=>(hviS l).trans (congrFun hSli l).symm),
    (fun l=>(hvjS l).trans (congrFun hSlj l).symm),hvgS,
    hviA.trans hAi.symm,hvjA.trans hAj.symm,hvgA.trans hAg'.symm,hTopG,
    (hPU.trans hJgR.symm),funext hviS,funext hviD,?_,
    funext hvjS,funext hvjD,?_,?_⟩,phys.hDy⟩
  · rw [funext (fun l=>funext (hhI l)),hYi,hcoordI]
    rfl
  · rw [funext (fun l=>funext (hhJ l))]
    rw [show Dj.y=(P.comp Jj)∘ownerCoordinate0453 from phys.hDy]
    change P ∘ (Jj ∘ Pi.basisFun ℂ (F j)) = (P.comp Jj) ∘ ownerCoordinate0453
    rw [hcoord]
    rfl
  · change finrank ℂ (span ℂ (Set.range (literalCoreColumn0134 Di Dj
        (fun (l : W i) (c : BLab i)=>vi (.w c l))
        (fun (l : WP i) (c : BLab i)=>∑ t : W i,vi (.w c t)*vi (.wp t l))
        (vj .anchor) (fun (l : W j) (c : BLab j)=>vj (.w c l))
        (fun (l : WC j) (c : BLab j)=>∑ t : W j,vj (.w c t)*vj (.wc t l))))) = _
    have hwi : (fun (l : W i) (c : BLab i)=>vi (.w c l))=w := funext fun l=>funext (hviW l)
    have hwpi : (fun (l : WP i) (c : BLab i)=>∑ t : W i,vi (.w c t)*vi (.wp t l)) =
        (fun l=>w (.inl l)) := funext fun l=>funext (hviWP l)
    have hwj : (fun (l : W j) (c : BLab j)=>vj (.w c l))=v := funext fun l=>funext (hvjW l)
    have hwcj : (fun (l : WC j) (c : BLab j)=>∑ t : W j,vj (.w c t)*vj (.wc t l)) =
        (fun l=>v (.inr l)) := funext fun l=>funext (hvjWC l)
    rw [hwi,hwpi,hvjA,hwj,hwcj]
    have hwp_eq : (fun l : WP i => w (Sum.inl l)) = w ∘ (Sum.inl : WP i→W i) := rfl
    have hwc_eq : (fun l : WC j => v (Sum.inr l)) = v ∘ (Sum.inr : WC j→W j) := rfl
    rw [hwp_eq,hwc_eq]
    change finrank ℂ (span ℂ (Set.range (literalCoreColumn0134 phys.Di phys.Dj phys.w
      (phys.w ∘ Sum.inl) phys.a0 phys.v (phys.v ∘ Sum.inr)))) = _
    simpa only [coreMark0134,Fintype.card_sum,WP,WC,W,i,j] using phys.hH0

#print axioms x2_long_marked_native_slots1550
end RectangularH3.X2
