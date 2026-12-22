import X2ActualMarkedPointedReadback0812
import X2MarkedPhysicalRecord0450
import X2MarkedNativeTable0450
import X2ActualMarkedJSlots0411
import X2PaperAmbientReceiver0225
import Mathlib.Tactic.FinCases
import X2ShortH0ThreeSlotsSameRaw0450
import X2AnchoredMarkedISlots0143
import X2ActualMarkedPointedSlots0812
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
chart, for the six-distinct placement with marked primary, marked
secondary and pointed receiver. Does not assume the native rank or
any abstract active-owner/admission predicate. -/
theorem x2_actual_marked_short_same_raw_pointed_g0711
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (idx : Fin 6 ↪ Fin a)
    (hijN : finRotate a (idx 0)=idx 1) (hjO : (G.trans (finRotate a)) (idx 0)=idx 3)
    (hiN : finRotate a (idx 1)=idx 2) (hiO : (G.trans (finRotate a)) (idx 1)=idx 4)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (p : Fin a) (_hp : finRotate a p=idx 3) (hgp : idx 3≠p) (hip : idx 1≠p) (hjp : idx 0≠p)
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
      (SY : YTopSplit0203 ℂ B Q T g (Fin b) I) (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J)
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
      let Raw := CR ⊕ (Σ u,CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀ (W u) (WP u) (OC u)
        (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))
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
  intro i j g W WP WC V₁ V₂ V₃ e SY eZ Jref hJref hTopRef hOCi hOCj hBasicG hGtG hAG hOG hCardG O NN OO Raw
  obtain ⟨x,vi,vj,vg,hData⟩ :=
    x2_actual_marked_pointed_slots0812 (B:=B) (Q:=Q) (T:=T) (OC:=OC) (EC:=EC)
      (IZ:=IZ) (I:=I) (J₀:=J₀) (J:=J)
      ha G idx hijN hjO hiN hiO hgN hgO
      hD hDout d r m hr hrj hRg starI starJ starG star hsI hsJ hsG
      Ui Ug P hPU hjCard hDi hDg phys e SY Jref hJref hTopRef hOCi hOCj
      hBasicG hGtG hAG hOG hCardG
  exact x2_actual_marked_pointed_readback0812
    (B:=B) (Q:=Q) (T:=T) (OC:=OC) (EC:=EC) (IZ:=IZ) (I:=I) (J₀:=J₀) (J:=J)
    G idx p hgp hip hjp d r m starI starJ star Ui Ug P phys e SY eZ x vi vj vg hData

#print axioms x2_actual_marked_short_same_raw_pointed_g0711
end RectangularH3.X2
