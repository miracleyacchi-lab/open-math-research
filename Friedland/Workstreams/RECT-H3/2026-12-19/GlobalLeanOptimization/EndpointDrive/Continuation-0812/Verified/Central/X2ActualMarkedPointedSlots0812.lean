import X2MarkedPhysicalRecord0450
import X2MarkedNativeTable0450
import X2ActualMarkedJSlots0411
import X2PaperAmbientReceiver0225
import Mathlib.Tactic.FinCases
import X2ShortH0ThreeSlotsSameRaw0450
import X2AnchoredMarkedISlots0143
import X2ActualPointedMixedTarget0812
import X2SameReceiverTop2159
import X2InitialOwnerSlopes1818

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1
open RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Card budget of the actual pointed receiver's declared source banks.
The finite labelled equivalence supplies this directly, before the dependent
raw record is introduced. -/
private theorem pointed_target_card_budget0812
    {B T U E : Type*} [Fintype B] [Fintype T] [Fintype U] [Fintype E]
    (d r : ℕ) (hr : r≤d)
    (e : (B⊕T) ≃ (Fin (d-r)⊕Fin r)⊕(Fin (d-r)⊕U)⊕E) :
    d+(Fintype.card (Fin (d-r))+Fintype.card U)≤Fintype.card (B⊕T) ∧
    d-r≤Fintype.card (Fin (d-r))+Fintype.card U := by
  have h := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_fin,Nat.sub_add_cancel hr] at h
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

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

omit [DecidableEq J] [Fintype I] [Fintype J₀] [DecidableEq J₀] [Fintype J] in
/-- An actual strict short H₀ witness in the one original mixed polynomial
chart, for the six-distinct placement with marked primary, marked
secondary and pointed receiver. Does not assume the native rank or
any abstract active-owner/admission predicate. -/
theorem x2_actual_marked_pointed_slots0812
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (idx : Fin 6 ↪ Fin a)
    (hijN : finRotate a (idx 0)=idx 1) (hjO : (G.trans (finRotate a)) (idx 0)=idx 3)
    (hiN : finRotate a (idx 1)=idx 2) (hiO : (G.trans (finRotate a)) (idx 1)=idx 4)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (hD : ∀u,2≤M u+M (finRotate a u)-b)
    (hDout : ∀u,M u+M (finRotate a u)-b < b-M ((G.trans (finRotate a)) u))
    (d r : Fin a→ℕ) (m : ℕ) (hr : r (idx 1)≤d (idx 1))
    (hrj : r (idx 0)≤d (idx 0)) (hRg : r (idx 3)≤d (idx 3))
    [Subsingleton (T (idx 0))]
    (starI : T (idx 1)) (starJ : T (idx 0)) (starG : Q (idx 3)⊕T (idx 3)) (star : ∀u,Option (Q u⊕T u))
    (hsI : star (idx 1)=some (.inr starI)) (hsJ : star (idx 0)=some (.inr starJ)) (hsG : star (idx 3)=some starG)
    (Ui Ug : Submodule ℂ (Fin b→ℂ)) (P : (Fin b→ℂ)→ₗ[ℂ](IZ→ℂ))
    (hPU : P.ker=Ug)
    (hjCard : Fintype.card (F (idx 0))=M (idx 0))
    (hDi : finrank ℂ Ui=M (idx 1)) (hDg : finrank ℂ Ug=M (idx 3))
    (phys : MarkedShortPhysical0450 (J:=J) (d (idx 1)) (r (idx 1)) (d (idx 0)) (r (idx 0))
      m (M (idx 2)) (M (idx 4)) Ui Ug P (SL (idx 1)) (SL (idx 0))
      (SL (idx 1) (.inr (.inr starI))) 0 starJ) :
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
      (SY : YTopSplit0203 ℂ B Q T g (Fin b) I)
      (Jref : (F g→ℂ)→ₗ[ℂ](Fin b→ℂ)),
    Jref.range=Ug → Function.Bijective (frameTop0203 SY Jref) →
    (Fintype.card (WP i)+Fintype.card (OC i)=m) →
    (Fintype.card (WP j)+Fintype.card (OC j)+Fintype.card IZ=Fintype.card (F j)) →
    (2*d g-r g≤Fintype.card (B g)) →
    (d g<Fintype.card (B g)) →
    (Fintype.card (W g)=M g+M (idx 4)-b) →
    (Fintype.card (WP g⊕OC g)=M g+M (idx 5)-b) →
    (M g=Fintype.card (F g)) →
      let O (u : Fin a) := x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) u
      let NN (u : Fin a) : Matrix (Fin b) (V₁ u) (MvPolynomial CR ℂ) :=
        cotypeUniversalIntersection1352 (O u) (O (finRotate a u))
      let OO (u : Fin a) : Matrix (Fin b) (V₂ u) (MvPolynomial CR ℂ) :=
        cotypeUniversalIntersection1352 (O u) (O ((G.trans (finRotate a)) u))
      let Slots := fun u : Fin a=>CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀
        (W u) (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u)
      ∃ (x : CR→ℂ) (vi : Slots i→ℂ) (vj : Slots j→ℂ) (vg : Slots g→ℂ),
        let Jg := (cotypeMixedOwnerFrame2253 vg (star g) (e g)
          ((NN g).map (eval x)) ((OO g).map (eval x)) ((O g).map (eval x))).mulVecLin
        Function.Bijective (frameTop0203 SY Jg) ∧ P.ker=Jg.range ∧ Function.Surjective P ∧
        (∀ l,vi (.slope l)=SL i l) ∧ (∀ l,vi (.speed l)=SL i l) ∧ vi .anchor=0 ∧
        (∀ l row,cotypeMixedOwnerFrame2253 vi (star i) (e i)
          ((NN i).map (eval x)) ((OO i).map (eval x)) ((O i).map (eval x)) row l =
          (phys.Jp ∘ Pi.basisFun ℂ (F i)) l row) ∧
        (∀ l : W i,∀ c : B i,vi (.w c l)=phys.w l c) ∧
        (∀ l : WP i,∀ c : B i,(∑ t : W i,vi (.w c t)*vi (.wp t l))=phys.w (.inl l) c) ∧
        (∀ l,vj (.slope l)=SL j l) ∧ (∀ l,vj (.speed l)=SL j l) ∧ vj .anchor=0 ∧
        (∀ l row,cotypeMixedOwnerFrame2253 vj (star j) (e j)
          ((NN j).map (eval x)) ((OO j).map (eval x)) ((O j).map (eval x)) row l =
          (phys.Jj ∘ Pi.basisFun ℂ (F j)) l row) ∧
        (∀ l : W j,∀ c : B j,vj (.w c l)=phys.v l c) ∧
        (∀ l : WC j,∀ c : B j,(∑ t : W j,vj (.w c t)*vj (.wc t l))=phys.v (.inr l) c) ∧
        (∀ l,vg (.slope l)=SL g l) ∧ vg .anchor=0 := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  intro i j g W WP WC V₁ V₂ V₃ e SY Jref hJref hTopRef hOCi hOCj hBasicG hGtG hAG hOG hCardG O NN OO Slots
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
  obtain ⟨x,GO,hxJ,hxI,hxN,hxG,hxF,hxGO,hGOU,hGOD,hGDis⟩ :=
    x2_marked_native_table0450 ha G idx hgN hgO (d i) (r i) (d j) (r j) m
      Ui Ug P (sl i) (sl j) (sl i (.inr (.inr starI))) 0 starJ phys hD hDout hDi hDg hjCard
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
  let mg := Fintype.card (WP g) + Fintype.card (OC g)
  obtain ⟨hcapG,hsmallG⟩ := pointed_target_card_budget0812 (d g) (r g) hRg (e g)
  obtain ⟨vg,hvgI,hvgR,hvgS,hvgA⟩ :=
    x2_actual_pointed_mixed_target0812 (K:=ℂ) (B:=B g) (T:=Q g⊕T g)
      (J:=J₀) (U:=OC g) (E:=EC g) (N:=Fin b) (V₃:=Fin (M g))
      (V₁:=Fin (M (finRotate a g))) (V₂:=Fin (M ((G.trans (finRotate a)) g))) (Ω:=CR)
      (d g) (r g) mg hRg hBasicG hGtG hcapG hsmallG
      (sl g) (sl g) (fun _=>0) 0 starG (star g) hsG (hs g) (fun l=>hz g _) (Ne.symm (hz g _))
      (e g) rfl (O g) (O (finRotate a g)) (O ((G.trans (finRotate a)) g)) x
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
  refine ⟨x,vi,vj,vg,hTopG,hPU.trans hJgR.symm,hPonto,hviS,hviD,hviA,?_,hviW,hviWP,
    hvjS,hvjD,hvjA,?_,hvjW,hvjWC,hvgS,hvgA⟩
  · intro l row
    rw [hsI]
    exact hviY l row
  · intro l row
    rw [hsJ]
    exact hvjY l row

#print axioms x2_actual_marked_pointed_slots0812
end RectangularH3.X2
