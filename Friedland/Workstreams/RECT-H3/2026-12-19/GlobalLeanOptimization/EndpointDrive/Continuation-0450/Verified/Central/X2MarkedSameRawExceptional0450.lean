import X2MixedSameRawRank0411
import X2ExceptionalBasicImage0450
import X2ExceptionalLiteralFree0453
import X2NativeProfileMatrix0245
import X2CotypeMixedNativeOrigin2253
import X2NativePivotGuard0245
import Mathlib.Algebra.MvPolynomial.Monad
namespace RectangularH3.X2
open Matrix MvPolynomial RectangularH3.X1 Module LinearMap Submodule
variable {K G I₀ J₀ I Iphys J Ω : Type*} [Field K]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G → Type*}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
variable [∀g,Fintype (W g)] [∀g,Fintype (V₁ g)] [∀g,Fintype (V₂ g)] [∀g,Fintype (V₃ g)]
variable [Fintype I₀] [Fintype J₀] [Fintype I] [Fintype Iphys] [Fintype J]
variable [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
local notation "F" => Site0203 B Q T
local notation "Slots" => (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g) (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σg,Slots g))

/-- The actual marked-secondary witness supplies the exceptional Hall
rank on precisely its original raw point, keeping the projected j
bank and the H0 rank from the marked physical construction. This
is the literal (78) lower bound, not a stronger saturation claim. -/
theorem x2_marked_same_raw_exceptional0450
    (star : ∀u,Option (Q u ⊕ T u)) (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
    (Next : ∀u,Matrix I₀ (V₁ u) (MvPolynomial Ω K))
    (Out : ∀u,Matrix I₀ (V₂ u) (MvPolynomial Ω K))
    (Own : ∀u,Matrix I₀ (V₃ u) (MvPolynomial Ω K))
    (t : Raw→K) (g p i j : G) (s : Finset (rawBasic0134 (B:=B)))
    (hOwn : ∀ l∈s,l.1=j)
    (hAll : ∀ l : B j,(⟨j,l⟩ : rawBasic0134 (B:=B))∈s)
    (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (P : (I₀→K)→ₗ[K](Iphys→K)) (hP : Function.Surjective P)
    (Jj : (F j→K)→ₗ[K](Iphys→K)) :
    let orig := x2CotypeMixedNativeOrigin2253 (WC:=WC) (J₀:=J₀) star e Next Out Own
    let A := decodeNative0203 (x2CotypeMixedNativeChart2253 star e
      (fun x u=>(Next u).map (eval x)) (fun x u=>(Out u).map (eval x))
      (fun x u=>(Own u).map (eval x)) t)
    let lift := nativeBasicLift0203 (K:=K) (B:=B j) (E:=Q j⊕T j)
    let h0 := Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j)
    P.ker=(nativeYMarked0203 A g).range →
    (∀l : F j,P ((A.donor j).y l)=Jj (Pi.basisFun K (F j) l)) →
    (h0+s.card≤finrank K (lift.range.map Jj)*Fintype.card J) →
    ∀ _hp : NativePivotGuard0203 A g p SY SZ,
    (((nativeProfileMatrix0245 g p i j SY SZ ∅).map (bind₁ orig)).map (eval t)).rank=h0 →
    h0+s.card≤(((nativeProfileMatrix0245 g p i j SY SZ s).map (bind₁ orig)).map (eval t)).rank := by
  classical
  intro orig A lift h0 hKer hY hBudget hp hH
  let qZ := actualNormalizedQuot0203 SZ (nativeZUsed0203 A g p) hp.zTop
  let D : X2RawReceiver0134 K G Iphys J B Q T W WP WC :=
    ⟨fun u=>(A.donor u).project P qZ,A.w,A.wp,A.wc,A.anchor⟩
  let H0 := span K (Set.range (D.core i j))
  have hSpan := x2_exceptional_basic_image_read0450 D j Jj hY s hOwn hAll
  have hRead0 := x2_mixed_same_raw_rank0411 star e Next Out Own t g p i j
    (∅ : Finset (rawBasic0134 (B:=B))) SY SZ P hP hKer hp
  change _ = (augmentedFreeThird0134 (D.core i j) D.freeBasicY ∅).rank at hRead0
  have hEmpty := augmented_freeThird_rank_readback0134 (D.core i j) D.freeBasicY ∅
  change _ = finrank K H0 + finrank K (⊥ : Submodule K ((Iphys×J→K) ⧸ H0)) at hEmpty
  rw [finrank_bot,add_zero] at hEmpty
  have hDim : finrank K H0=h0 := hEmpty.symm.trans (hRead0.symm.trans hH)
  have hB : s.card+finrank K H0≤
      finrank K (span K (Set.range (fun l : s=>D.freeBasicY l)))*Fintype.card J := by
    rw [hDim,hSpan,add_comm]
    exact hBudget
  have hHall := exceptional_literal_Hall0453 D.freeBasicY s H0 hB
  rw [←finite_sup_map_mkQ0113] at hHall
  have hRead := x2_mixed_same_raw_rank0411 star e Next Out Own t g p i j s SY SZ P hP hKer hp
  change _=(augmentedFreeThird0134 (D.core i j) D.freeBasicY s).rank at hRead
  rw [hRead,augmented_freeThird_rank_readback0134]
  change h0+s.card≤finrank K H0 + finrank K ↑(s.sup
    (fun l=>((freeThirdColumn0134 (J:=J) (D.freeBasicY l)).range).map H0.mkQ))
  omega
#print axioms x2_marked_same_raw_exceptional0450
end RectangularH3.X2
