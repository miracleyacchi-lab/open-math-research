import X2MixedNativeRank2253
import X2NativePhysicalRank2113
import X2FullFreeColumnRank0134

namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1
open scoped BigOperators

variable {K G I₀ J₀ I Iphys J Ω : Type*} [Field K]
universe uW
variable {B Q T WP OC EC V₁ V₂ V₃ : G → Type*}
variable {W WC : G → Type uW}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
variable [∀g,Fintype (W g)] [∀g,Fintype (V₁ g)] [∀g,Fintype (V₂ g)] [∀g,Fintype (V₃ g)]

variable [Fintype I₀] [Fintype J₀] [Fintype I] [Fintype Iphys] [Fintype J]
variable [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]

local notation "F" => Site0203 B Q T
local notation "Slots" =>
  (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g)
    (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σ g, Slots g))

/-- Read the actual physical H₀ finrank directly into the same native raw point.
The physical finrank and each active owner admission remain explicit hypotheses. -/
theorem x2_mixed_H0_finrank_to_raw0143
    (star : ∀u,Option (Q u ⊕ T u)) (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
    (Next : ∀u,Matrix I₀ (V₁ u) (MvPolynomial Ω K))
    (Out : ∀u,Matrix I₀ (V₂ u) (MvPolynomial Ω K))
    (Own : ∀u,Matrix I₀ (V₃ u) (MvPolynomial Ω K))
    (x : Ω → K) (Active : G → Prop)
    (g p i j : G) (hg : Active g) (hi : Active i) (hj : Active j)
    (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (A : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC)
    (hP : NativePivotGuard0203 A g p SY SZ)
    (hOwner : ∀u, Active u → ∃ v : Slots u → K,
      (∀ l j,cotypeMixedOwnerFrame2253 v (star u) (e u) ((Next u).map (eval x)) ((Out u).map (eval x)) ((Own u).map (eval x)) j l =
        (A.donor u).y l j) ∧
      (∀ l,v (.slope l) = (A.donor u).slope l) ∧
      (∀ l,v (.speed l) = (A.donor u).speed l) ∧
      (∀ l j,v (.third l j) = (A.donor u).z l j) ∧
      (∀ l b,v (.w b l) = A.w u l b) ∧
      (∀ l b,∑ k : W u, v (.w b k) * v (.wp k l) = A.wp u l b) ∧
      (∀ l b,∑ k : W u, v (.w b k) * v (.wc k l) = A.wc u l b) ∧
      v .anchor = A.anchor u)
    (Pg : (I₀→K) →ₗ[K] (Iphys→K)) (hPg : Function.Surjective Pg)
    (hKer : Pg.ker=(nativeYMarked0203 A g).range)
    :
    let qZ := actualNormalizedQuot0203 SZ (nativeZUsed0203 A g p) hP.zTop
    let D : X2RawReceiver0134 K G Iphys J B Q T W WP WC :=
      ⟨fun u => (A.donor u).project Pg qZ,A.w,A.wp,A.wc,A.anchor⟩
    finrank K (Submodule.span K (Set.range (D.core i j))) =
      Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) →
    ∃ t : Raw→K, t ∘ Sum.inl=x ∧
      (((nativeProfileMatrix0245 g p i j SY SZ (∅ : Finset (rawBasic0134 (B:=B)))).map
        (bind₁ (x2CotypeMixedNativeOrigin2253 star e Next Out Own))).map (eval t)).rank =
        Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) := by
  classical
  intro qZ D hH₀
  obtain ⟨t,ht,hNative⟩ :=
    x2_mixed_native_rank_from_active_slots2253 star e Next Out Own x Active g p i j ∅
      hg hi hj (by simp) SY SZ A hP hOwner
  have hPhys := x2_native_physical_rank2113 A g p i j SY SZ hP Pg hPg hKer ∅
  change (normalizedFullFree0203 A g p i j SY SZ hP ∅).rank =
    (augmentedFreeThird0134 (D.core i j) D.freeBasicY ∅).rank at hPhys
  have hEmpty := augmented_freeThird_rank_readback0134 (D.core i j) D.freeBasicY ∅
  let H₀ := Submodule.span K (Set.range (D.core i j))
  change _ = finrank K H₀ + finrank K (⊥ : Submodule K (((Iphys × J) → K) ⧸ H₀)) at hEmpty
  rw [finrank_bot,add_zero] at hEmpty
  exact ⟨t,ht,hNative.trans (hPhys.trans (hEmpty.trans hH₀))⟩

#print axioms x2_mixed_H0_finrank_to_raw0143
end RectangularH3.X2
