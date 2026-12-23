import X2MarkedPhysicalRecord0450
import X2AmbientCollisionRead1059
import X2MarkedCollisionJRecord1059
import X2ActualMarkedJSlots0411
import X2PaperAmbientReceiver0225
import Mathlib.Tactic.FinCases
import X2ShortH0ThreeSlotsSameRaw0450
import X2AnchoredMarkedISlots0143
import X2ActualNoneReceiverTarget0225
import X2SameReceiverTop2159
import X2InitialOwnerSlopes1818

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1
open RectangularH3.EarlyTransport46
open scoped BigOperators

variable {a b R : ℕ} {B Q T OC EC : Fin a → Type} {IZ I J₀ J : Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
  [Fintype IZ] [Fintype I] [Fintype J₀] [DecidableEq J₀] [Fintype J] [DecidableEq J]

local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "SL" => x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
local notation "CR" => (Σ u : Fin a,Fin b × Fin (M u))
local notation "CN" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

omit [DecidableEq J] in
/-- An actual strict short H₀ witness in the one original mixed polynomial
chart, for the out(g)=j collision placement with marked primary, marked
secondary and unpointed receiver. Does not assume the native rank or
any abstract active-owner/admission predicate. -/
theorem x2_actual_marked_collision_j_short_same_raw1059
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (idx : Fin 6 → Fin a)
    (hFirst : Function.Injective (idx ∘ Fin.castSucc : Fin 5→Fin a)) (hCollision : idx 5=idx 0)
    (hijN : finRotate a (idx 0)=idx 1) (hjO : (G.trans (finRotate a)) (idx 0)=idx 3)
    (hiN : finRotate a (idx 1)=idx 2) (hiO : (G.trans (finRotate a)) (idx 1)=idx 4)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (p : Fin a) (_hp : finRotate a p=idx 3) (hgp : idx 3≠p) (hip : idx 1≠p) (hjp : idx 0≠p)
    (hD : ∀u,2≤M u+M (finRotate a u)-b)
    (hDout : ∀u,M u+M (finRotate a u)-b < b-M ((G.trans (finRotate a)) u))
    (d r : Fin a→ℕ) (m : ℕ) (hr : r (idx 1)≤d (idx 1))
    (hrj : r (idx 0)≤d (idx 0)) (hRg : r (idx 3)=d (idx 3))
    [Subsingleton (T (idx 0))]
    (starI : T (idx 1)) (starJ : T (idx 0)) (star : ∀u,Option (Q u⊕T u))
    (hsI : star (idx 1)=some (.inr starI)) (hsJ : star (idx 0)=some (.inr starJ)) (hsG : star (idx 3)=none)
    (Ui Ug : Submodule ℂ (Fin b→ℂ)) (P : (Fin b→ℂ)→ₗ[ℂ](IZ→ℂ))
    (hPU : P.ker=Ug)
    (hjCard : Fintype.card (F (idx 0))=M (idx 0))
    (hDi : finrank ℂ Ui=M (idx 1)) (hDg : finrank ℂ Ug=M (idx 3))
    (phys₀ : MarkedShortPhysical0450 (J:=J) (d (idx 1)) (r (idx 1)) (d (idx 0)) (r (idx 0))
      m (M (idx 2)) (M (idx 4)) Ui Ug P (SL (idx 1)) (SL (idx 0))
      (SL (idx 1) (.inr (.inr starI))) 0 starJ)
    (hiCard : Fintype.card (F (idx 1))=M (idx 1))
    (hm : m=M (idx 1)+M (idx 4)-b) :
    let i := idx 1
    let j := idx 0
    let g := idx 3
    let W := fun u => Fin (d u-r u) ⊕ Fin (r u)
    let WP := fun u => Fin (d u-r u)
    let WC := fun u => Fin (r u)
    let V₁ := fun u => CN (M u) (M (finRotate a u))
    let V₂ := fun u => CN (M u) (M ((G.trans (finRotate a)) u))
    let V₃ := fun u => Fin (M u)
    ∀ (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
      (SY : YTopSplit0203 ℂ B Q T g (Fin b) I) (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J)
      (Jref : (F g→ℂ)→ₗ[ℂ](Fin b→ℂ)),
    Jref.range=Ug → Function.Bijective (frameTop0203 SY Jref) →
    (Fintype.card (WP i)+Fintype.card (OC i)=m) →
    (Fintype.card (WP j)+Fintype.card (OC j)+Fintype.card IZ=Fintype.card (F j)) →
    (Fintype.card (W g)≤Fintype.card (B g)) →
    (Fintype.card (W g)=M g+M (idx 4)-b) →
    (Fintype.card (WP g⊕OC g)=M g+M (idx 5)-b) →
    (M g=Fintype.card (F g)) →
      let O (u : Fin a) := x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) u
      let NN (u : Fin a) : Matrix (Fin b) (V₁ u) (MvPolynomial CR ℂ) :=
        cotypeUniversalIntersection1352 (O u) (O (finRotate a u))
      let OO (u : Fin a) : Matrix (Fin b) (V₂ u) (MvPolynomial CR ℂ) :=
        cotypeUniversalIntersection1352 (O u) (O ((G.trans (finRotate a)) u))
      let Raw := CR ⊕ (Σ u,CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀ (W u) (WP u) (OC u)
        (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))
      ∃ t : Raw→ℂ,
        let A := decodeNative0203 (x2CotypeMixedNativeChart2253 star e
          (fun x u=>(NN u).map (eval x)) (fun x u=>(OO u).map (eval x))
          (fun x u=>(O u).map (eval x)) t)
        P.ker=(nativeYMarked0203 A g).range ∧
        P ∘ (A.donor j).y=(P.comp phys₀.Jj)∘ownerCoordinate0453 ∧
        NativePivotGuard0203 A g p SY (cotypeOriginalThirdSplit1702 (K:=ℂ) g p eZ) ∧
        (((nativeProfileMatrix0245 g p i j SY (cotypeOriginalThirdSplit1702 (K:=ℂ) g p eZ)
          (∅ : Finset (rawBasic0134 (B:=B)))).map
          (bind₁ (x2CotypeMixedNativeOrigin2253 star e NN OO O))).map (eval t)).rank =
            Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  intro i j g W WP WC V₁ V₂ V₃ e SY eZ Jref hJref hTopRef hOCi hOCj hBasicG hAG hOG hCardG O NN OO Raw
  have hUiDim : finrank ℂ Ui=finrank ℂ (F i→ℂ) := by
    rw [hDi,Module.finrank_fintype_fun_eq_card,hiCard]
  have hFP : finrank ℂ (Fin b→ℂ)=b :=
    (Module.finrank_fintype_fun_eq_card ℂ).trans (Fintype.card_fin _)
  obtain ⟨_,hPair,_⟩ := x2_paper_floor_cotype2159 ha G hD hDout
  have hPairi := hPair i (idx 4)
  have hPairj := hPair j g
  have hDo := hDout g
  change M (idx 3)+M (finRotate a (idx 3))-b < b-M ((G.trans (finRotate a)) (idx 3)) at hDo
  rw [hgN,hgO,hCollision] at hDo
  have hBud : m+(finrank ℂ Ug+Fintype.card (F j)-finrank ℂ (Fin b→ℂ))≤finrank ℂ Ui := by
    rw [hDg,hjCard,hFP,hDi]
    change b≤M (idx 1)+M (idx 4) at hPairi
    change b≤M (idx 0)+M (idx 3) at hPairj
    omega
  obtain ⟨phys,_,hNewJ,_,_,_,_,_,_,hSep⟩ :=
    x2_marked_collision_j_record1059 (d i) (r i) (d j) (r j) m (M (idx 2)) (M (idx 4))
      Ui Ug P (SL i) (SL j) (SL i (.inr (.inr starI))) 0 starJ phys₀ hPU hUiDim hBud
  rw [←hNewJ]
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
  let id5 : Fin 5 ↪ Fin a := ⟨idx ∘ Fin.castSucc,hFirst⟩
  let X : Fin 5→Submodule ℂ (Fin b→ℂ) :=
    ![phys.Jj.range,Ui,phys.Next,Ug,phys.Out]
  have hJdim : finrank ℂ phys.Jj.range=M j := by
    rw [LinearMap.finrank_range_of_inj phys.hJjI,Module.finrank_fintype_fun_eq_card]
    exact hjCard
  have hX (u : Fin 5) : finrank ℂ (X u)=M (id5 u) := by
    fin_cases u
    · exact hJdim
    · exact hDi
    · exact phys.hNextDim
    · exact hDg
    · exact phys.hOutDim
  obtain ⟨x,hx,_,_,_,_⟩ :=
    x2_ambient_collision_read1059 (K:=ℂ) ha (R:=R) G id5 0
      hgN.symm (hCollision.symm.trans hgO.symm) X phys.hOutUg phys.hJjUg hSep hD hDout hX
  have hxJ : ((O j).map (eval x)).mulVecLin.range=phys.Jj.range := hx 0
  have hxI : ((O i).map (eval x)).mulVecLin.range=Ui := hx 1
  have hxN : ((O (idx 2)).map (eval x)).mulVecLin.range=phys.Next := hx 2
  have hxG : ((O g).map (eval x)).mulVecLin.range=Ug := hx 3
  have hxF : ((O (idx 4)).map (eval x)).mulVecLin.range=phys.Out := hx 4
  let GO := phys.Jj.range
  have hxGO : ((O (idx 5)).map (eval x)).mulVecLin.range=GO := by rw [hCollision]; exact hxJ
  have hGOU : GO⊔Ug=⊤ := phys.hJjUg
  have hGOD : finrank ℂ GO=M (idx 5) := by rw [hCollision]; exact hJdim
  have hGDis : Disjoint (Ug⊓phys.Out) (Ug⊓GO) := hSep
  let Next := phys.Next
  let Out := phys.Out
  let Jp := phys.Jp
  let Jj := phys.Jj
  let Di := phys.Di
  let z' := phys.z'
  let w := phys.w
  let v := phys.v
  let N := phys.N
  have hUiNext := phys.hUiNext
  have hOutUi := phys.hOutUi
  have hOutUg := phys.hOutUg
  have hOD := phys.hOutDim
  have hWd := phys.hWi
  have hNm := phys.hN
  have hSN := phys.hSN
  have hNW := phys.hNW
  have hJpRange := phys.hJpRange
  have hNextKer := phys.hNextKer
  have hOutKer := phys.hOutKer
  have hYi := phys.hYi
  have hSi := phys.hSi
  have hVi := phys.hVi
  have hv := phys.hV
  have hY := phys.hYj
  have hJUi := phys.hJjUi
  have hJUg := phys.hJjUg
  have hJNext := phys.hJNext
  have hJOut := phys.hJOut
  have hJW := phys.hJW
  have hJS := phys.hJS
  have hH₀ := phys.hH0
  let Ri : LiteralDonor0134 ℂ (B i) (Q i⊕T i) (Fin b) J₀ :=
    ⟨sl i,sl i,Jp ∘ Pi.basisFun ℂ (F i),fun _=>0⟩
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
      x Ri (d i) (r i) hr w (hs i) 0 (.inr starI) (e i) N hOutSize hWd hSN hNW
      hiNspan hiOspan hiR
      (by
        change ((Urow (finRotate a i)).mkQ.comp (show Matrix (Fin b) (F i) ℂ from fun row l=>Ri.y l row).mulVecLin).ker=_
        rw [hNear,hRiM]; exact hNextKer)
      (by
        change ((Urow ((G.trans (finRotate a)) i)).mkQ.comp (show Matrix (Fin b) (F i) ℂ from fun row l=>Ri.y l row).mulVecLin).ker=_
        rw [hFar,hRiM]; exact hOutKer)
  let _ : IsEmpty (WP g) := by
    change IsEmpty (Fin (d g-r g))
    rw [hRg,Nat.sub_self]
    infer_instance
  have hN_j : Urow (finRotate a j)=Ui := (congrArg Urow hijN).trans hxI
  have hO_j : Urow ((G.trans (finRotate a)) j)=Ug := (congrArg Urow hjO).trans hxG
  obtain ⟨vj,hvjY,hvjS,hvjD,_,hvjW,hvjWP,hvjWC,hvjA⟩ :=
    x2_actual_marked_j_slots0411 (J₀:=J₀)
      (O j) (O (finRotate a j)) (O ((G.trans (finRotate a)) j))
      x Jj P Ui (d j) (r j) hrj v hv (sl j) (sl j) (fun _=>0) (hs j) 0 starJ (e j)
      hOCj hY hJUi (hPU.symm ▸ hJUg) hxJ hN_j (hO_j.trans hPU.symm)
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
  obtain ⟨vg,hvgI,hvgR,_,hvgS,_,_,hvgA⟩ :=
    x2_actual_none_receiver_target0225 (J:=J₀) (H:=WC g) (sl g) (sl g) (fun _=>0) 0 (e g) hBasicG
      (O g) (O (finRotate a g)) (O ((G.trans (finRotate a)) g)) x
      hgNspan hgOspan hgDis hgA hgO' hgCard
  let Jg := (cotypeMixedOwnerFrame2253 vg (star g) (e g)
    ((NN g).map (eval x)) ((OO g).map (eval x)) ((O g).map (eval x))).mulVecLin
  have hgframe : Jg = (cotypeStarlessOwnerFrame2253 vg (e g)
    ((NN g).map (eval x)) ((OO g).map (eval x)) ((O g).map (eval x))).mulVecLin := by
    dsimp [Jg]
    rw [hsG]
    rfl
  have hJgI : Function.Injective Jg := hgframe.symm ▸ hvgI
  have hJgR : Jg.range=Ug := by rw [hgframe,hvgR]; exact hxG
  have hPonto : Function.Surjective P := by
    intro y
    obtain ⟨z,h⟩ := hY y
    exact ⟨Jj z,h⟩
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
  refine Exists.imp (fun _ h=>h.2) (x2_short_H0_from_three_slots_same_raw0450 star e NN OO O x g p i j hgp hij hig hip hjg hjp
    vi vj vg sl (fun _=>0) hviS hvjS hvgS hviA hvjA hvgA hs (fun u l=>hz u _) (fun u l=>hz u _)
    SY eZ P hPonto Di Dj Zu hZi hZj hTopG (hPU.trans hJgR.symm)
    ((funext hviS).trans hSi.symm) ((funext hviD).trans hVi.symm) ?_
    (funext hvjS) (funext hvjD) ?_ ?_)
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
        (fun l=>v (.inr l)) := funext fun l=>funext (hvjWC l)
    rw [hwi,hwpi,hvjA,hwj,hwcj]
    simpa only [coreMark0134,Fintype.card_sum] using hH₀

#print axioms x2_actual_marked_collision_j_short_same_raw1059
end RectangularH3.X2
