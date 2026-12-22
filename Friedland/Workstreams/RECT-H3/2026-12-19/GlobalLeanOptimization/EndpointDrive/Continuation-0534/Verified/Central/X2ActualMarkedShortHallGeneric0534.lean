import X2ActualMarkedShortHallOriginal0534
import X2MixedPivotOpen0338
import X2NativeFixedBasicRank0534
import X2CotypeMixedNativeOrigin2253
import X2CotypeRawOpen1352
import Mathlib.Algebra.MvPolynomial.Monad
namespace RectangularH3.X2
open MvPolynomial Matrix Module Submodule RectangularH3.X1 RectangularH3.Contact
variable {K G I₀ J₀ I J Ω : Type*} [Field K]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G→Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
  [∀u,Fintype (V₁ u)] [∀u,Fintype (V₂ u)] [∀u,Fintype (V₃ u)]
  [Fintype I₀] [Fintype J₀] [Fintype I] [Fintype J]
local notation "F" => Site0203 B Q T
local notation "Slots" => (fun u=>CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀
  (W u) (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))
local notation "Raw" => (Ω⊕(Σ u,Slots u))

/-- The actual marked/ordinary receiver witness yields a true nonzero
rank minor on the common ORIGINAL raw space, not just on the space of
arbitrary independent native columns. The selected original label set
is fixed at the witness and retained when choosing the later common point. -/
theorem x2_mixed_fixed_basic_generic0534
    (star : ∀u,Option (Q u⊕T u)) (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
    (Next : ∀u,Matrix I₀ (V₁ u) (MvPolynomial Ω K))
    (Out : ∀u,Matrix I₀ (V₂ u) (MvPolynomial Ω K))
    (Own : ∀u,Matrix I₀ (V₃ u) (MvPolynomial Ω K))
    (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (roster : Finset (rawBasic0134 (B:=B))) :
    let _orig := x2CotypeMixedNativeOrigin2253 (WC:=WC) (J₀:=J₀) star e Next Out Own
    let Read t := decodeNative0203 (x2CotypeMixedNativeChart2253 star e
      (fun x u=>(Next u).map (eval x)) (fun x u=>(Out u).map (eval x))
      (fun x u=>(Own u).map (eval x)) t)
    Generic (fun t : Raw→K=>NativePivotGuard0203 (Read t) g p SY SZ) →
    (∃ t : Raw→K, ∃ hp : NativePivotGuard0203 (Read t) g p SY SZ, ∃ s : Finset (rawBasic0134 (B:=B)),
      s⊆roster ∧ let R := normalizedPhysicalRow0203 (Read t) g p SY SZ hp
      span K (Set.range (R.core i j)) ⊔
        span K (Set.range (fun l:s=>ordinary0134 (R.donor l.val.1) (.inl l.val.2)))=⊤) →
    ∃ s : Finset (rawBasic0134 (B:=B)),s⊆roster ∧
      Generic (fun t : Raw→K=>∃ hp : NativePivotGuard0203 (Read t) g p SY SZ,
        let R := normalizedPhysicalRow0203 (Read t) g p SY SZ hp
        span K (Set.range (R.core i j)) ⊔
          span K (Set.range (fun l:s=>ordinary0134 (R.donor l.val.1) (.inl l.val.2)))=⊤) := by
  classical
  intro orig Read hG hWitness
  obtain ⟨t₀,hp₀,s,hs,hS⟩ := hWitness
  let M := (nativeFixedBasicPoly0534 g p i j SY SZ s).map (bind₁ orig)
  have hRank (t : Raw→K) (hp : NativePivotGuard0203 (Read t) g p SY SZ) :
      (M.map (eval t)).rank=(nativeFixedBasicMat0534 (normalizedPhysicalRow0203 (Read t) g p SY SZ hp) i j s).rank := by
    let y : NativeCoord0203 G I₀ J₀ B Q T W WP WC→K := fun l=>eval t (orig l)
    have hData : decodeNative0203 y=Read t :=
      congrArg decodeNative0203 (x2_cotype_mixed_native_origin_read2253 star e Next Out Own t)
    have hp' : NativePivotGuard0203 (decodeNative0203 y) g p SY SZ := hData.symm ▸ hp
    have he : M.map (eval t) = (nativeFixedBasicPoly0534 g p i j SY SZ s).map (eval y) := by
      ext r c
      exact eval₂Hom_bind₁ (RingHom.id K) t orig (nativeFixedBasicPoly0534 g p i j SY SZ s r c)
    rw [he,native_fixed_basic_rank_read0534 y g p i j SY SZ hp'
      ((native_y_det_iff0245 y g SY).mpr hp'.yTop)
      ((native_z_det_iff0245 y g p SZ).mpr hp'.zTop) s]
    have hAlign (a r : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (h : a=r)
        (ha : NativePivotGuard0203 a g p SY SZ) (hr : NativePivotGuard0203 r g p SY SZ) :
        normalizedPhysicalRow0203 a g p SY SZ ha=normalizedPhysicalRow0203 r g p SY SZ hr := by
      subst r
      rfl
    rw [hAlign _ _ hData hp' hp]
  have h0 : (M.map (eval t₀)).rank=Fintype.card I*Fintype.card J := by
    rw [hRank t₀ hp₀, native_fixed_basic_rank_iff0534]
    exact hS
  refine ⟨s,hs,((generic_rank_at_least_witness_0113 M t₀).and hG).mono ?_⟩
  intro t h
  refine ⟨h.2,?_⟩
  apply (native_fixed_basic_rank_iff0534 _ i j s).mp
  have hLe := h.1
  rw [h0,hRank t h.2] at hLe
  apply Nat.le_antisymm _ hLe
  exact (Matrix.rank_le_card_height _).trans (by rw [Fintype.card_prod])
#print axioms x2_mixed_fixed_basic_generic0534
end RectangularH3.X2

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1 RectangularH3.Contact RectangularH3.EarlyTransport46
open scoped BigOperators
variable {a b R : ℕ} {B Q T : Fin a→Type} {IZ J₀ J : Type}
  [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [Fintype IZ] [Fintype J₀] [DecidableEq J₀] [Fintype J] [DecidableEq J]
local notation "F" => Site0203 B Q T
local notation "M" => balancedOwner100 a R
local notation "SL" => x2InitialOwnerSlope1818 (B:=B) (Q:=Q) (T:=T)
local notation "CR" => (Σ u : Fin a,Fin b × Fin (M u))
local notation "CN" => (fun (m n : ℕ) => ((Fin b ↪ (Fin m ⊕ Fin n)) × (Fin m ⊕ Fin n)))

/-- Genuine generic rank-open for the marked-short original receiver from the integer owner ledger.
All dimensional inputs, actual physical record, and Hall charge are
supplied by (74),(78),(X1) and the same literal owner labels. The
basic-only capacity remains explicit: no assumption about extra columns
is silently added to the original theorem. -/
theorem x2_actual_marked_short_hall_original_generic0534
    (ha : 0<a) (G : Equiv.Perm (Fin a)) (idx : Fin 6↪Fin a)
    (hijN : finRotate a (idx 0)=idx 1) (hjO : (G.trans (finRotate a)) (idx 0)=idx 3)
    (hiN : finRotate a (idx 1)=idx 2) (hiO : (G.trans (finRotate a)) (idx 1)=idx 4)
    (hgN : finRotate a (idx 3)=idx 4) (hgO : (G.trans (finRotate a)) (idx 3)=idx 5)
    (hGi : G (idx 1)=idx 3)
    (p : Fin a) (hp : finRotate a p=idx 3) (hgp : idx 3≠p) (hip : idx 1≠p) (hjp : idx 0≠p)
    [Subsingleton (T (idx 0))]
    (starI : T (idx 1)) (starJ : T (idx 0)) (star : ∀u,Option (Q u⊕T u))
    (hsI : star (idx 1)=some (.inr starI)) (hsJ : star (idx 0)=some (.inr starJ)) (hsG : star (idx 3)=none)
    (hn : ∀u,u≠finRotate a u) (ho : ∀u,u≠(G.trans (finRotate a)) u)
    (hno : ∀u,finRotate a u≠(G.trans (finRotate a)) u)
    (y : Fin a→ℕ) (δ : ℕ) :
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
    (∀u,2≤d u) → (∀u,d u<b-M (G u)) → (∀u,d u<b-M (out u)) →
    (∀u,b-M (G u)+3≤pc u) → (∀u,0<rem u→2*d u-rem u≤pc u) →
    (∀u,Fintype.card (B u)=pc u) → (∀u,Fintype.card (Q u)=q u) →
    (∀u,Fintype.card (T u)=eps u) → (∀u,star u=none→eps u=0) →
    Fintype.card IZ=b-M g →
    pc i+eps i+q j+eps j≤Fintype.card J →
    ((pc i+eps i)*(d i+1)-r i) + (q j*(d j+1)+eps j*(r j+1)) + δ =
      (b-M g)*Fintype.card J →
    (a-4)*(b-M g)+pc j≤δ →
    pc j + ((b-M g)-min (b-M g) (pc j-(d j-r j)))*Fintype.card J≤δ →
    δ≤roster.card →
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
    ∃ SY : YTopSplit0203 ℂ B Q T g (Fin b) S, ∃ s : Finset (rawBasic0134 (B:=B)),s⊆roster ∧
      Generic (fun t : Raw→ℂ=>∃ hp : NativePivotGuard0203 (Rec t) g p SY SZ,
        let R := normalizedPhysicalRow0203 (Rec t) g p SY SZ hp
        span ℂ (Set.range (R.core i j)) ⊔
        span ℂ (Set.range (fun l:s=>ordinary0134 (R.donor l.val.1) (.inl l.val.2)))=⊤) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ=>(n:ℂ)) Nat.cast_injective
  intro i j g next out d o q rem eps r pc W WP WC OC EC V₁ V₂ V₃ S roster
    hD hK hOut hBasic hMass hB hQ hT hNone hIZ hShort h78 hX1a hX1b hEnough e eZ O NN OO NB OB MB SZ Raw Rec
  obtain ⟨SY,t,hp₀,s,hs,hSpan⟩ := x2_actual_marked_short_hall_original0534 ha G idx hijN hjO hiN hiO hgN hgO hGi
    p hp hgp hip hjp starI starJ star hsI hsJ hsG hn ho hno y δ
    hD hK hOut hBasic hMass hB hQ hT hNone hIZ hShort h78 hX1a hX1b hEnough e eZ
  have hG := x2_mixed_pivot_open_from_y0338 star e NN OO O g p hgp SY SZ ⟨t,hp₀.yTop⟩
  obtain ⟨l,hl,hGen⟩ := x2_mixed_fixed_basic_generic0534 star e NN OO O g p i j SY SZ roster
    hG ⟨t,hp₀,s,hs,hSpan⟩
  exact ⟨SY,l,hl,hGen⟩
#print axioms x2_actual_marked_short_hall_original_generic0534
end RectangularH3.X2
