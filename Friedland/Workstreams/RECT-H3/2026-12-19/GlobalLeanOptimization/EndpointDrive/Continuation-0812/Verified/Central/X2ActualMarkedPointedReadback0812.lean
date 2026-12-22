import X2MarkedPhysicalRecord0450
import X2MarkedNativeTable0450
import X2ActualMarkedJSlots0411
import X2PaperAmbientReceiver0225
import Mathlib.Tactic.FinCases
import X2ShortH0ThreeSlotsSameRaw0450
import X2AnchoredMarkedISlots0143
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

omit [DecidableEq J] [(u : Fin a) → Fintype (OC u)] [(u : Fin a) → Fintype (EC u)] in
/-- An actual strict short H₀ witness in the one original mixed polynomial
chart, for the six-distinct placement with marked primary, marked
secondary and pointed receiver. Does not assume the native rank or
any abstract active-owner/admission predicate. -/
theorem x2_actual_marked_pointed_readback0812
    (G : Equiv.Perm (Fin a)) (idx : Fin 6 ↪ Fin a)
    (p : Fin a) (hgp : idx 3≠p) (hip : idx 1≠p) (hjp : idx 0≠p)
    (d r : Fin a→ℕ) (m : ℕ)
    [Subsingleton (T (idx 0))]
    (starI : T (idx 1)) (starJ : T (idx 0)) (star : ∀u,Option (Q u⊕T u))
    (Ui Ug : Submodule ℂ (Fin b→ℂ)) (P : (Fin b→ℂ)→ₗ[ℂ](IZ→ℂ))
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
      (SY : YTopSplit0203 ℂ B Q T g (Fin b) I) (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J),
      let O (u : Fin a) := x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) u
      let NN (u : Fin a) : Matrix (Fin b) (V₁ u) (MvPolynomial CR ℂ) :=
        cotypeUniversalIntersection1352 (O u) (O (finRotate a u))
      let OO (u : Fin a) : Matrix (Fin b) (V₂ u) (MvPolynomial CR ℂ) :=
        cotypeUniversalIntersection1352 (O u) (O ((G.trans (finRotate a)) u))
      let Raw := CR ⊕ (Σ u,CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀ (W u) (WP u) (OC u)
        (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))
      let Slots := fun u : Fin a=>CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀
        (W u) (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u)
      ∀ (x : CR→ℂ) (vi : Slots i→ℂ) (vj : Slots j→ℂ) (vg : Slots g→ℂ),
        (let Jg := (cotypeMixedOwnerFrame2253 vg (star g) (e g)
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
        (∀ l,vg (.slope l)=SL g l) ∧ vg .anchor=0 ) →
      ∃ t : Raw→ℂ,
        let A := decodeNative0203 (x2CotypeMixedNativeChart2253 star e
          (fun x u=>(NN u).map (eval x)) (fun x u=>(OO u).map (eval x))
          (fun x u=>(O u).map (eval x)) t)
        P.ker=(nativeYMarked0203 A g).range ∧
        P ∘ (A.donor j).y=(P.comp phys.Jj)∘ownerCoordinate0453 ∧
        NativePivotGuard0203 A g p SY (cotypeOriginalThirdSplit1702 (K:=ℂ) g p eZ) ∧
        (((nativeProfileMatrix0245 g p i j SY (cotypeOriginalThirdSplit1702 (K:=ℂ) g p eZ)
          (∅ : Finset (rawBasic0134 (B:=B)))).map
          (bind₁ (x2CotypeMixedNativeOrigin2253 star e NN OO O))).map (eval t)).rank =
            Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  intro i j g W WP WC V₁ V₂ V₃ e SY eZ O NN OO Raw Slots x vi vj vg hData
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
  obtain ⟨hTopG,hKer,hPonto,hviS,hviD,hviA,hhI,hviW,hviWP,
    hvjS,hvjD,hvjA,hhJ,hvjW,hvjWC,hvgS,hvgA⟩ := hData
  let Di := phys.Di
  let Jj := phys.Jj
  let Jp := phys.Jp
  let z' := phys.z'
  let w := phys.w
  let v := phys.v
  have hSi := phys.hSi
  have hVi := phys.hVi
  have hYi := phys.hYi
  have hH₀ := phys.hH0
  have hij : i≠j := fun h=>(by decide : (1 : Fin 6)≠0) (idx.injective h)
  have hig : i≠g := fun h=>(by decide : (1 : Fin 6)≠3) (idx.injective h)
  have hjg : j≠g := fun h=>(by decide : (0 : Fin 6)≠3) (idx.injective h)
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
  refine Exists.imp (fun _ h=>h.2) (x2_short_H0_from_three_slots_same_raw0450 star e NN OO O x g p i j hgp hij hig hip hjg hjp
    vi vj vg sl (fun _=>0) hviS hvjS hvgS hviA hvjA hvgA hs (fun u l=>hz u _) (fun u l=>hz u _)
    SY eZ P hPonto Di Dj Zu hZi hZj hTopG hKer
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

#print axioms x2_actual_marked_pointed_readback0812
end RectangularH3.X2
