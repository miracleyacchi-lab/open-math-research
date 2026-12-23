import X2StarlessJOriginalCarryOfNative1405
import X2ActualStarlessJCollisionNativeAllG1225
namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.EarlyTransport46 RectangularH3.Contact
open scoped BigOperators
variable {a b R : ℕ} {B Q T : Fin a→Type} {J₀ J : Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [Fintype J₀] [DecidableEq J₀] [Fintype J] [DecidableEq J]
local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "SL" => x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
local notation "CR" => (Σ u : Fin a,Fin b × Fin (M u))
local notation "CN" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

/-- The marked-short original receiver INCLUDING all actual nonbasic remainder
columns. The exact (75) deficit ledger supplies the full available roster
capacity, instead of requiring δ≤basic.card. Extra columns use the actual
full owner and the common source deformation, not arbitrary vectors. -/
theorem x2_actual_starless_j_collision_full_original_markedi_allg1405
    (ha : 7≤a) (G : Equiv.Perm (Fin a)) (idx : Fin 6→Fin a) (hFirst : Function.Injective (idx ∘ Fin.castSucc : Fin 5→Fin a))
    (t : Fin 3) (hCollision : idx 5=idx (Fin.castLE (by decide : 3≤6) t))
    (hijN : finRotate a (idx 0)=idx 1) (hjO : (G.trans (finRotate a)) (idx 0)=idx 3)
    (hiN : finRotate a (idx 1)=idx 2) (hiO : (G.trans (finRotate a)) (idx 1)=idx 4)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (hGi : G (idx 1)=idx 3)
    (p : Fin a) (hp : finRotate a p=idx 3) (hgp : idx 3≠p) (hip : idx 1≠p) (hjp : idx 0≠p)
    [IsEmpty (T (idx 0))]
    (star : ∀u,Option (Q u⊕T u))
    (hsJ : star (idx 0)=none) (starI : T (idx 1)) (hsI : star (idx 1)=some (.inr starI))
    (hn : ∀u,u≠finRotate a u) (ho : ∀u,u≠(G.trans (finRotate a)) u)
    (hno : ∀u,finRotate a u≠(G.trans (finRotate a)) u)
    (y : Fin a→ℕ) (δ σ : ℕ) :
    let i := idx 1
    let j := idx 0
    let g := idx 3
    let next := finRotate a
    let out := G.trans next
    let d := fun u=>M u+M (next u)-b
    let o := fun u=>M u+M (out u)-b
    let q := fun u=>y u/d u
    let rem := fun u=>y u%d u
    let eps := fun u=>if rem u=0 then 0 else 1
    let r := fun u=>if rem u=0 then d u else rem u
    let pc := fun u=>M u-q u-eps u
    let W := fun u=>Fin (d u-r u)⊕Fin (r u)
    let WP := fun u=>Fin (d u-r u)
    let WC := fun u=>Fin (r u)
    let OC := fun u=>Fin (o u-(d u-r u))
    let EC := fun u=>Fin (M u-(d u+o u))
    let V₁ := fun u=>CN (M u) (M (next u))
    let V₂ := fun u=>CN (M u) (M (out u))
    let V₃ := fun u=>Fin (M u)
    let S := Fin (b-M g)
    let roster := (Finset.univ : Finset (rawBasic0134 (B:=B))).filter (fun l=>l.1≠g ∧ l.1≠p ∧ l.1≠i)
    let free := (Finset.univ : Finset (Σu,Q u⊕T u)).filter (fun l=>l.1≠g ∧ l.1≠p ∧ l.1≠j ∧
      (l.1≠i ∨ l.2.isLeft))
    (∀u,2≤d u) → (∀u,d u<b-M (G u)) → (∀u,d u<b-M (out u)) →
    (∀u,b-M (G u)+3≤pc u) → (∀u,0<rem u→2*d u-rem u≤pc u) →
    (∀u,Fintype.card (B u)=pc u) → (∀u,Fintype.card (Q u)=q u) →
    (∀u,Fintype.card (T u)=eps u) → (∀u,star u=none → eps u=0) →
    (rem i=0→star i=none) →
    (0<rem i→∃ starI : T i,star i=some (.inr starI)) →
    pc i+eps i+q j+eps j≤Fintype.card J →
    ((pc i+eps i)*(d i+1)-rem i) + (q j*(d j+1)+eps j*(r j+1)) + δ =
      (b-M g)*Fintype.card J →
    (a-3)*(b-M g)≤δ →
    δ=R-M g-M p-pc i-eps i-q j-eps j-σ →
    ∀ (e : ∀u,F u ≃ W u⊕(WP u⊕OC u)⊕EC u) (eZ : J₀ ≃ (F g⊕F p)⊕J),
    let O := fun u=>x2LiteralOwnerMatrix0225 (K:=ℂ) (m:=M) (b:=b) u
    let NN := fun u=>cotypeUniversalIntersection1352 (O u) (O (next u))
    let OO := fun u=>cotypeUniversalIntersection1352 (O u) (O (out u))
    let NB := fun x u=>(NN u).map (eval x)
    let OB := fun x u=>(OO u).map (eval x)
    let MB := fun x u=>(O u).map (eval x)
    let SZ := cotypeOriginalThirdSplit1702 (K:=ℂ) g p eZ
    let Raw := CR ⊕ (Σu,CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀ (W u) (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))
    let Rec := fun t : Raw→ℂ => decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
    ∃ (SY : YTopSplit0203 ℂ B Q T g (Fin b) S) (t : Raw→ℂ),
      ∃ h : NativePivotGuard0203 (Rec t) g p SY SZ, ∃ s : Finset (rawBasic0134 (B:=B)), s⊆roster ∧
        ∃ se : Finset (Σu,Q u⊕T u), se⊆free ∧
        let R := normalizedPhysicalRow0203 (Rec t) g p SY SZ h
        Submodule.span ℂ (Set.range (nativeFixedBasicMat0534 R i j s).col) ⊔
          Submodule.span ℂ (Set.range (fun l : se=>ordinary0134 (R.donor l.val.1) (.inr l.val.2)))=⊤ := by
  classical
  intro i j g next out d o q rem eps r pc W WP WC OC EC V₁ V₂ V₃ S roster free
    hD hK hOut hBasic hMass hB hQ hT hNone hSI0 hSI1 hShort h78 h75b h75 e eZ O NN OO NB OB MB SZ Raw Rec
  have ha₀ : 0<a := by omega
  have hInput := x2_actual_starless_j_collision_native_actual_p_allg_guard1225
    ha₀ G idx hFirst t hCollision hijN hjO hiN hiO hgN hgO hGi p hp hgp hip hjp starI star hsI hsJ hn ho hno
    y hD hK hOut hBasic hMass hB hQ hT hNone hShort e eZ
  exact x2_actual_starless_j_collision_original_carry_of_native1405
    ha G idx hFirst t hCollision hijN hjO hiN hiO hgN hgO hGi p hp hgp hip hjp star hsJ hn ho hno
    y δ σ hD hK hOut hBasic hMass hB hQ hT hNone hSI0 hSI1 hShort h78 h75b h75 e eZ hInput
#print axioms x2_actual_starless_j_collision_full_original_markedi_allg1405
end RectangularH3.X2
