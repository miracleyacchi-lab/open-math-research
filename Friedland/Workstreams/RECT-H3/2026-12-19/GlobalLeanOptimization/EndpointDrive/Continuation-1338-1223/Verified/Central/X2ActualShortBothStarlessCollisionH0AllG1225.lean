import X2ActualBothStarlessCollisionSlotsAllG1225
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

variable {a b R : ℕ} {B Q T OC EC : Fin a → Type} {IZ I J₀ J : Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (OC u)] [∀u,Fintype (EC u)]
  [Fintype IZ] [Fintype I] [Fintype J₀] [DecidableEq J₀] [Fintype J] [DecidableEq J]

local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "CR" => (Σ u : Fin a,Fin b × Fin (M u))
local notation "CN" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

/-- An actual strict short H₀ witness in the one original mixed polynomial
chart, for the six-distinct placement with marked primary, starless
secondary and unpointed receiver. Does not assume the native rank or
any abstract active-owner/admission predicate. -/
theorem x2_actual_short_both_starless_collision_H0_allg1225
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (idx : Fin 6→Fin a) (hFirst : Function.Injective (idx ∘ Fin.castSucc : Fin 5→Fin a))
    (t : Fin 3) (hCollision : idx 5=idx (Fin.castLE (by decide : 3≤6) t))
    (hijN : finRotate a (idx 0)=idx 1) (hjO : (G.trans (finRotate a)) (idx 0)=idx 3)
    (hiN : finRotate a (idx 1)=idx 2) (hiO : (G.trans (finRotate a)) (idx 1)=idx 4)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (actualP : Fin a) (hgp₀ : idx 3 ≠ actualP) (hip₀ : idx 1 ≠ actualP) (hjp₀ : idx 0 ≠ actualP)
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
    let V₃ := fun u => Fin (M u)
    ∀ (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
      (SY : YTopSplit0203 ℂ B Q T g (Fin b) I) (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J)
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
      let Raw := CR ⊕ (Σ u,CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀ (W u) (WP u) (OC u)
        (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))
      ∃ t : Raw→ℂ,
        (((nativeProfileMatrix0245 g p i j SY (cotypeOriginalThirdSplit1702 (K:=ℂ) g p eZ)
          (∅ : Finset (rawBasic0134 (B:=B)))).map
          (bind₁ (x2CotypeMixedNativeOrigin2253 star e NN OO O))).map (eval t)).rank =
            Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) := by
  classical
  intro i j g p W WP WC V₁ V₂ V₃ e SY eZ Jref hJref hTopRef hOCi hOCj hBasicG hGtG hAG hOG hCardG v hv O NN OO Raw
  obtain ⟨D⟩ := x2_actual_both_starless_collision_slots_allg1225 ha G idx hFirst t hCollision hijN hjO hiN hiO hgN hgO actualP hgp₀ hip₀ hjp₀
    hD hDout d r m hr hRj hRg hRi star hsI hsJ hNoneG
    hbud hgt hcap hsmall routine basicSecondary Ui Ug P hPU hPui hUi hK hShort
    hW hN hNextDim hOutDim hPos hjCard hDi hDg hRoom hKj hDj
    e SY eZ Jref hJref hTopRef hOCi hOCj hBasicG hGtG hAG hOG hCardG v hv
  have hPonto : Function.Surjective P := by
    intro x
    obtain ⟨u,hu⟩:=hPui x
    exact ⟨u,hu⟩
  let sl := x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
  have hs (u : Fin a) : Function.Injective (sl u) := by
    intro l l' hl
    have he : (Fintype.equivFin (F u) l).val+1=(Fintype.equivFin (F u) l').val+1 := Nat.cast_injective hl
    exact (Fintype.equivFin (F u)).injective (Fin.ext (Nat.add_right_cancel he))
  have hz (u : Fin a) (l : F u) : sl u l≠0 := by
    intro h
    have he : (Fintype.equivFin (F u) l).val+1=0 := Nat.cast_injective (R:=ℂ) (h.trans Nat.cast_zero.symm)
    omega
  have hij : i≠j := fun h=>(by decide : (1 : Fin 5)≠0) (hFirst h)
  have hig : i≠g := fun h=>(by decide : (1 : Fin 5)≠3) (hFirst h)
  have hjg : j≠g := fun h=>(by decide : (0 : Fin 5)≠3) (hFirst h)
  obtain ⟨t,_,_,_,hRank⟩ := x2_collision_h0_of_slots1225 star e NN OO O g p i j hgp₀ hij hig hip₀ hjg hjp₀
    sl (fun _=>0) hs (fun u l=>hz u _) (fun u l=>hz u _) SY eZ P hPonto D
  exact ⟨t,hRank⟩

#print axioms x2_actual_short_both_starless_collision_H0_allg1225
end RectangularH3.X2
