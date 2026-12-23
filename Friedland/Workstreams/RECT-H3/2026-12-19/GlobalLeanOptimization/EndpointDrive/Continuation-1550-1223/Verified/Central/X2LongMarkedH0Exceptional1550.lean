import X2LongMarkedNativeSlots1550
import X2MarkedSameRawExceptional0450
namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.Contact
open RectangularH3.EarlyTransport46
open scoped BigOperators

variable {a b R ell : ℕ} {pc qc ec : Fin a→ℕ} {OC EC : Fin a→Type} {J₀ : Type}
  [∀u,Fintype (OC u)] [∀u,Fintype (EC u)] [Fintype J₀] [DecidableEq J₀]
local notation "BLab" => (fun u=>Fin (pc u))
local notation "QLab" => (fun u=>Fin (qc u))
local notation "TLab" => (fun u=>Fin (ec u))
local notation "JLab" => Fin ell

local notation "F" => Site0203 BLab QLab TLab
local notation "M" => balancedOwner100 a R
local notation "SL" => x2InitialOwnerSlope1818 (B:=BLab) (Q:=QLab) (T:=TLab)
local notation "CR" => (Σ u : Fin a,Fin b × Fin (M u))
local notation "CN" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

/-- The actual original marked primary and secondary geometry gives
both the empty H0 rank and the whole-j augmented profile rank at the
SAME original raw native witness. -/
theorem x2_long_marked_h0_exceptional1550
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (idx : Fin 6↪Fin a)
    (hijN : finRotate a (idx 0)=idx 1) (hjO : (G.trans (finRotate a)) (idx 0)=idx 3)
    (hiN : finRotate a (idx 1)=idx 2) (hiO : (G.trans (finRotate a)) (idx 1)=idx 4)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (p : Fin a) (hp : finRotate a p=idx 3) (hgp : idx 3≠p) (hip : idx 1≠p) (hjp : idx 0≠p)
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
      Ui Ug P starJ)
    (hM : ∀u,M u=Fintype.card (F u)) :
    let i := idx 1
    let j := idx 0
    let g := idx 3
    let W := fun u => Fin (d u-r u) ⊕ Fin (r u)
    let WP := fun u => Fin (d u-r u)
    let WC := fun u => Fin (r u)
    let next := finRotate a
    let out := G.trans next
    let V₁ := fun u => CN (M u) (M (next u))
    let V₂ := fun u => CN (M u) (M (out u))
    let V₃ := fun u => Fin (M u)
    let S := Fin (b-M g)
    let roster := (Finset.univ : Finset (rawBasic0134 (B:=BLab))).filter (fun l=>l.1≠g ∧ l.1≠p ∧ l.1≠i)
    let sr := roster.filter (fun l=>l.1=j)
    let h0 := Fintype.card (coreMark0134 (B:=BLab) (Q:=QLab) (T:=TLab) (W:=W) (WP:=WP) (WC:=WC) i j)
    ∀ (e : ∀u,F u ≃ W u⊕(WP u⊕OC u)⊕EC u) (eZ : J₀ ≃ (F g⊕F p)⊕JLab)
      (SY : YTopSplit0203 ℂ BLab QLab TLab g (Fin b) S) (Jref : (F g→ℂ)→ₗ[ℂ](Fin b→ℂ)),
    Jref.range=Ug → Function.Bijective (frameTop0203 SY Jref) →
    (∀u,Fintype.card (W u)=M u+M (next u)-b) →
    (∀u,Fintype.card (WP u⊕OC u)=M u+M (out u)-b) →
    2*d g-r g≤Fintype.card (BLab g) → d g<Fintype.card (BLab g) →
    Fintype.card (WP i)+Fintype.card (OC i)=m →
    Fintype.card (WP j)+Fintype.card (OC j)+(b-M g)=Fintype.card (F j) →
    h0+sr.card ≤ min (b-M g) (pc j-(d j-r j))*Fintype.card JLab →
    let O := fun u=>x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) u
    let NN := fun u=>cotypeUniversalIntersection1352 (O u) (O (next u))
    let OO := fun u=>cotypeUniversalIntersection1352 (O u) (O (out u))
    let SZ := cotypeOriginalThirdSplit1702 (K:=ℂ) g p eZ
    let Raw := CR ⊕ (Σu,CotypeOwnerSlot1444 (BLab u) (QLab u⊕TLab u) J₀ (W u) (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))
    let orig := x2CotypeMixedNativeOrigin2253 (WC:=WC) (J₀:=J₀) star e NN OO O
    ∃ t : Raw→ℂ,
      (((nativeProfileMatrix0245 g p i j SY SZ (∅ : Finset (rawBasic0134 (B:=BLab)))).map (bind₁ orig)).map (eval t)).rank=h0 ∧
      h0+sr.card≤(((nativeProfileMatrix0245 g p i j SY SZ sr).map (bind₁ orig)).map (eval t)).rank := by
  classical
  intro i j g W WP WC next out V₁ V₂ V₃ S roster sr h0 e eZ SY Jref hJrefRange hTop hA hO hBasicG hGtG hOCi hOCj hExBudget O NN OO SZ Raw orig
  let NB := fun x u=>(NN u).map (eval x)
  let OB := fun x u=>(OO u).map (eval x)
  let MB := fun x u=>(O u).map (eval x)
  let Rec := fun t : Raw→ℂ => decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
  have hMem (l : rawBasic0134 (B:=BLab)) : l∈roster ↔ l.1≠g ∧ l.1≠p ∧ l.1≠i := by simp [roster]
  have hji : j≠i := fun h=>(by decide : (0 : Fin 6)≠1) (idx.injective h)
  have hjg : j≠g := fun h=>(by decide : (0 : Fin 6)≠3) (idx.injective h)
  have hAg : Fintype.card (W g)=M g+M (idx 4)-b := by
    have hh:=hA g
    change Fintype.card (W g)=M g+M (finRotate a (idx 3))-b at hh
    rwa [hgN] at hh
  have hOg : Fintype.card (WP g⊕OC g)=M g+M (idx 5)-b := by
    have hh:=hO g
    change Fintype.card (WP g⊕OC g)=M g+M ((G.trans (finRotate a)) (idx 3))-b at hh
    rwa [hgO] at hh
  obtain ⟨sl,anchor,hS,hB,hT,D,hDy⟩ := x2_long_marked_native_slots1550 ha G idx hijN hjO hiN hiO hgN hgO p hp hgp hip hjp
    hD hDout d r m hr hrj hRg starI starJ star hsI hsJ hNoneG Ui Ug P hPU hjCard hDi hDg phys e SY eZ Jref
    hJrefRange hTop hOCi hOCj hBasicG hGtG hAg hOg (hM g)
  have hPonto : Function.Surjective P := by intro x; obtain ⟨u,hu⟩:=phys.hYj x; exact ⟨phys.Fj u,hu⟩
  obtain ⟨t,hKer,hJY,hPiv,hCore⟩ := x2_collision_h0_of_slots1225 star e NN OO O g p i j
    hgp hji.symm (fun h=>(by decide : (1:Fin 6)≠3) (idx.injective h)) hip hjg hjp
    sl anchor hS hB hT SY eZ P hPonto D
  have hOwn : ∀l∈sr,l.1=j := fun l h=>(Finset.mem_filter.mp h).2
  have hAll (l : BLab j) : (⟨j,l⟩ : rawBasic0134 (B:=BLab))∈sr := by
    exact Finset.mem_filter.mpr ⟨(hMem _).mpr ⟨hjg,hjp,hji⟩,rfl⟩
  have hY (l : F j) : P (((Rec t).donor j).y l)=(P.comp phys.Fj) (Pi.basisFun ℂ (F j) l) := by
    have hc : (ownerCoordinate0453 (k:=ℂ) : F j→F j→ℂ)=Pi.basisFun ℂ (F j) := by
      funext a c
      by_cases h : c=a <;> simp [ownerCoordinate0453,Pi.basisFun_apply,h]
    have hy := congrFun (hJY.trans hDy) l
    rw [hc] at hy
    exact hy
  have hAug := x2_marked_same_raw_exceptional0450 star e NN OO O t g p i j sr hOwn hAll SY SZ P hPonto
    (P.comp phys.Fj) hKer hY (by rw [phys.hBasic];exact hExBudget) hPiv hCore
  exact ⟨t,hCore,hAug⟩
#print axioms x2_long_marked_h0_exceptional1550
end RectangularH3.X2
