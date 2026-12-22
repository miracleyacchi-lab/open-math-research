import X2MixedReceiverThirdOnRaw0143
import X2MixedSameRawRank0411
import X2FullFreeColumnRank0134
namespace RectangularH3.X2
open Matrix MvPolynomial TensorProduct LinearMap Module Submodule RectangularH3.X1
open scoped BigOperators
variable {K G I₀ J₀ I Iphys J Ω : Type*} [Field K] [DecidableEq G] [DecidableEq J₀]
universe uW
variable {B Q T WP OC EC V₁ V₂ V₃ : G → Type*}
variable {W WC : G → Type uW}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
variable [∀g,Fintype (W g)] [∀g,Fintype (V₁ g)] [∀g,Fintype (V₂ g)] [∀g,Fintype (V₃ g)]
variable [Fintype I₀] [Fintype J₀] [Fintype I] [Fintype Iphys] [Fintype J]
variable [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
local notation "F" => Site0203 B Q T
local notation "Slots" => (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g) (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σg,Slots g))

theorem x2_short_physical_H0_same_raw0450
    (star : ∀u,Option (Q u ⊕ T u)) (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
    (Next : ∀u,Matrix I₀ (V₁ u) (MvPolynomial Ω K))
    (Out : ∀u,Matrix I₀ (V₂ u) (MvPolynomial Ω K))
    (Own : ∀u,Matrix I₀ (V₃ u) (MvPolynomial Ω K))
    (t : Raw→K) (g p i j : G) (hgp : g≠p)
    (hig : i≠g) (hip : i≠p) (hjg : j≠g) (hjp : j≠p)
    (SY : YTopSplit0203 K B Q T g I₀ I)
    (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J)
    (P : (I₀→K) →ₗ[K] (Iphys→K)) (hP : Function.Surjective P)
    (Di : LiteralDonor0134 K (B i) (Q i ⊕ T i) Iphys J)
    (Dj : LiteralDonor0134 K (B j) (Q j ⊕ T j) Iphys J)
    (z : ∀u,F u→J→K) (hzi : z i=Di.z) (hzj : z j=Dj.z) :
    let SZ := cotypeOriginalThirdSplit1702 (K:=K) g p eZ
    let R := decodeNative0203 (x2CotypeMixedNativeChart2253 star e
      (fun x u=>(Next u).map (eval x)) (fun x u=>(Out u).map (eval x))
      (fun x u=>(Own u).map (eval x)) t)
    Function.Bijective (frameTop0203 SY (nativeYMarked0203 R g)) →
    P.ker=(nativeYMarked0203 R g).range →
    (∀u, Function.Injective (R.donor u).slope) →
    (∀u (l : B u), (R.donor u).slope (.inl l)≠R.anchor u) →
    (∀u (l : T u), (R.donor u).slope (.inr (.inr l))≠R.anchor u) →
    (R.donor i).slope=Di.slope → (R.donor i).speed=Di.speed → P ∘ (R.donor i).y=Di.y →
    (R.donor j).slope=Dj.slope → (R.donor j).speed=Dj.speed → P ∘ (R.donor j).y=Dj.y →
    finrank K (span K (Set.range (literalCoreColumn0134 Di Dj (R.w i) (R.wp i) (R.anchor j) (R.w j) (R.wc j)))) =
      Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) →
    ∃ u : Raw→K,
      let A := decodeNative0203 (x2CotypeMixedNativeChart2253 star e
        (fun x u=>(Next u).map (eval x)) (fun x u=>(Out u).map (eval x))
        (fun x u=>(Own u).map (eval x)) u)
      u ∘ Sum.inl=t ∘ Sum.inl ∧
      P.ker=(nativeYMarked0203 A g).range ∧ P ∘ (A.donor j).y=Dj.y ∧
      NativePivotGuard0203 A g p SY SZ ∧
      (((nativeProfileMatrix0245 g p i j SY SZ (∅ : Finset (rawBasic0134 (B:=B)))).map
        (bind₁ (x2CotypeMixedNativeOrigin2253 star e Next Out Own))).map (eval u)).rank =
          Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) := by
  classical
  intro SZ R hY hKer hSl hB hT hSi hVi hYi hSj hVj hYj hRank
  let N := fun x u=>(Next u).map (eval x)
  let O := fun x u=>(Out u).map (eval x)
  let M := fun x u=>(Own u).map (eval x)
  obtain ⟨t',ht',hKeep,hZ,hThird⟩ := x2_mixed_receiver_third_on_raw0143 star e N O M t g p hgp eZ z
  let A := decodeNative0203 (x2CotypeMixedNativeChart2253 star e N O M t')
  have hYG : nativeYMarked0203 A g=nativeYMarked0203 R g := by
    unfold nativeYMarked0203
    rw [(hKeep g).1]
  let hp : NativePivotGuard0203 A g p SY SZ := by
    refine ⟨?_,hZ,?_,?_,?_⟩
    · rwa [hYG]
    · intro u
      rw [(hKeep u).2.1]
      exact hSl u
    · intro u l
      rw [(hKeep u).2.1,(hKeep u).2.2.2.2.2.2]
      exact hB u l
    · intro u l
      rw [(hKeep u).2.1,(hKeep u).2.2.2.2.2.2]
      exact hT u l
  let qZ := actualNormalizedQuot0203 SZ (nativeZUsed0203 A g p) hp.zTop
  have qi : qZ ∘ (A.donor i).z=Di.z := by
    funext l
    exact (hThird i hig hip l).trans (congrFun hzi l)
  have qj : qZ ∘ (A.donor j).z=Dj.z := by
    funext l
    exact (hThird j hjg hjp l).trans (congrFun hzj l)
  have hi : (A.donor i).project P qZ=Di := by
    change LiteralDonor0134.mk (A.donor i).slope (A.donor i).speed (P ∘ (A.donor i).y) (qZ ∘ (A.donor i).z) = Di
    rw [(hKeep i).1,(hKeep i).2.1,(hKeep i).2.2.1,hSi,hVi,hYi,qi]
  have hj : (A.donor j).project P qZ=Dj := by
    change LiteralDonor0134.mk (A.donor j).slope (A.donor j).speed (P ∘ (A.donor j).y) (qZ ∘ (A.donor j).z) = Dj
    rw [(hKeep j).1,(hKeep j).2.1,(hKeep j).2.2.1,hSj,hVj,hYj,qj]
  have hA : finrank K (span K (Set.range (literalCoreColumn0134 ((A.donor i).project P qZ)
      ((A.donor j).project P qZ) (A.w i) (A.wp i) (A.anchor j) (A.w j) (A.wc j)))) =
      Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) := by
    rw [hi,hj,(hKeep i).2.2.2.1,(hKeep i).2.2.2.2.1,(hKeep j).2.2.2.2.2.2,
      (hKeep j).2.2.2.1,(hKeep j).2.2.2.2.2.1]
    exact hRank
  let D : X2RawReceiver0134 K G Iphys J B Q T W WP WC :=
    ⟨fun u=>(A.donor u).project P qZ,A.w,A.wp,A.wc,A.anchor⟩
  have hD : finrank K (span K (Set.range (D.core i j))) =
      Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) := hA
  have hKer' : P.ker=(nativeYMarked0203 A g).range := hKer.trans (congrArg LinearMap.range hYG.symm)
  have hPhys := x2_mixed_same_raw_rank0411 star e Next Out Own t' g p i j
      (∅ : Finset (rawBasic0134 (B:=B))) SY SZ P hP hKer' hp
  change _ = (augmentedFreeThird0134 (D.core i j) D.freeBasicY ∅).rank at hPhys
  have hEmpty := augmented_freeThird_rank_readback0134 (D.core i j) D.freeBasicY ∅
  let H₀ := span K (Set.range (D.core i j))
  change _ = finrank K H₀ + finrank K (⊥ : Submodule K (((Iphys × J) → K) ⧸ H₀)) at hEmpty
  rw [finrank_bot,add_zero] at hEmpty
  exact ⟨t',ht',hKer',((congrArg (fun y => P ∘ y) (hKeep j).1).trans hYj),hp,
    hPhys.trans (hEmpty.trans hD)⟩

#print axioms x2_short_physical_H0_same_raw0450
end RectangularH3.X2
