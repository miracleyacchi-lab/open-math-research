import X2ActualResidualDeform0615
import X2NativeExtraInstall0615
import X2NativeFixedBasicRank0534

namespace RectangularH3.X2
open scoped BigOperators
variable {K G I J : Type*} [Field K]
variable {B Q T W WP WC : G→Type*} [∀u,Fintype (B u)]

/-- The true (54)/(69) core uses only the basic and star slots of
the primary donor, and the complete secondary donor. No primary
routine q value occurs in it. All other owners' extras are unused. -/
theorem x2_literal_core_extra_preserve0615
    (R R' : X2RawReceiver0134 K G I J B Q T W WP WC)
    (i j : G)
    (hSlope : ∀u,(R'.donor u).slope=(R.donor u).slope)
    (hSpeed : ∀u,(R'.donor u).speed=(R.donor u).speed)
    (hY : ∀u b,(R'.donor u).y (.inl b)=(R.donor u).y (.inl b))
    (hZ : ∀u b,(R'.donor u).z (.inl b)=(R.donor u).z (.inl b))
    (hIy : ∀ t:T i,(R'.donor i).y (.inr (.inr t))=(R.donor i).y (.inr (.inr t)))
    (hIz : ∀ t:T i,(R'.donor i).z (.inr (.inr t))=(R.donor i).z (.inr (.inr t)))
    (hJy : (R'.donor j).y=(R.donor j).y) (hJz : (R'.donor j).z=(R.donor j).z)
    (hW : R'.w=R.w) (hWp : R'.wp=R.wp) (hWc : R'.wc=R.wc) (hA : R'.anchor=R.anchor) :
    R'.core i j=R.core i j ∧
      ∀u b,ordinary0134 (R'.donor u) (.inl b)=ordinary0134 (R.donor u) (.inl b) := by
  constructor
  · funext m r
    rcases m with (l|l)
    · cases l with
      | basicOrd b=> simp only [X2RawReceiver0134.core,literalCoreColumn0134,primaryColumn0134,ordinary0134,hY,hZ]
      | specialOrd q=> simp only [X2RawReceiver0134.core,literalCoreColumn0134,primaryColumn0134,ordinary0134,hIy,hIz]
      | basicDiff b w=> simp only [X2RawReceiver0134.core,literalCoreColumn0134,primaryColumn0134,
          primaryDifference0134,hSlope,hSpeed,hY,hZ,hW]
      | specialDiff q w=> simp only [X2RawReceiver0134.core,literalCoreColumn0134,primaryColumn0134,
          primaryDifference0134,hSlope,hSpeed,hY,hIz,hWp]
    · cases l with
      | routineOrd q=> simp only [X2RawReceiver0134.core,literalCoreColumn0134,secondaryColumn0134,ordinary0134,hJy,hJz]
      | specialOrd q=> simp only [X2RawReceiver0134.core,literalCoreColumn0134,secondaryColumn0134,ordinary0134,hJy,hJz]
      | routineDiff q w=> simp only [X2RawReceiver0134.core,literalCoreColumn0134,secondaryColumn0134,
          secondaryDifference0134,hSlope,hJy,hJz,hW,hA]
      | specialDiff q w=> simp only [X2RawReceiver0134.core,literalCoreColumn0134,secondaryColumn0134,
          secondaryDifference0134,hSlope,hJy,hJz,hWc]
  · intro u b
    funext r
    simp only [ordinary0134,hY,hZ]
#print axioms x2_literal_core_extra_preserve0615
end RectangularH3.X2


namespace RectangularH3.X2
open Matrix Module Submodule LinearMap RectangularH3.X1
open scoped BigOperators
variable {K G I₀ J₀ I J Ω : Type*} [Field K] [Fintype G]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G→Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (W u)] [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
  [∀u,Fintype (V₁ u)] [∀u,Fintype (V₂ u)] [∀u,Fintype (V₃ u)]
  [Fintype I₀] [Fintype I] [Fintype J]
local notation "F" => Site0203 B Q T
local notation "Slots" => (fun u=>CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀
  (W u) (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))
local notation "Raw" => (Ω⊕(Σu,Slots u))

private theorem native_frame_congr0615 {V A T' F' : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup A] [Module K A]
    [AddCommGroup T'] [Module K T'] [AddCommGroup F'] [Module K F']
    (S : V ≃ₗ[K] A × T') (L M : F' →ₗ[K] V) (he : L=M)
    (h : Function.Bijective (frameTop0203 S L))
    (h' : Function.Bijective (frameTop0203 S M)) :
    actualNormalizedQuot0203 S L h=actualNormalizedQuot0203 S M h' := by
  subst M
  rfl

variable [Infinite K]

/-- From the true maximal selected basic state, fill the entire residual
with original unused extra labels on the SAME original raw chart.
No extra on g,p,j or the primary star is changed. The third factors are
the original independent raw slots, not a separate receiver record. -/
theorem x2_native_residual_carry0615
    (star : ∀u,Option (Q u⊕T u)) (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
    (Next : (Ω→K)→∀u,Matrix I₀ (V₁ u) K)
    (Out : (Ω→K)→∀u,Matrix I₀ (V₂ u) K)
    (Own : (Ω→K)→∀u,Matrix I₀ (V₃ u) K)
    (t : Raw→K) (g p i j : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (sBasic : Finset (rawBasic0134 (B:=B))) (free : Finset (Σu,Q u⊕T u))
    (hg : ∀ l∈free,l.1≠g) (hp₀ : ∀ l∈free,l.1≠p) (hj : ∀l∈free,l.1≠j)
    (hi : ∀ r:T i,(⟨i,Sum.inr r⟩ : Σu,Q u⊕T u)∉free) :
    let x := t ∘ Sum.inl
    let loc (u:G) : Slots u→K := fun s=>t (.inr ⟨u,s⟩)
    let A := decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t)
    let Y := fun u=>cotypeMixedOwnerFrame2253 (loc u) (star u) (e u) (Next x u) (Out x u) (Own x u)
    ∀ hp : NativePivotGuard0203 A g p SY SZ,
    let P := actualNormalizedQuot0203 SY (nativeYMarked0203 A g) hp.yTop
    let R := normalizedPhysicalRow0203 A g p SY SZ hp
    let fixed := nativeFixedBasicMat0534 R i j sBasic
    (∀u,(x2MixedOwnerSource0338 (loc u) (star u) (e u)).det≠0) →
    (∀ l∈free,Function.Surjective (P.comp (Y l.1).mulVecLin)) →
    finrank K ((I×J→K) ⧸ span K (Set.range fixed.col)) ≤ free.card →
    ∃ s : Finset (Σu,Q u⊕T u),s⊆free ∧
      ∃ t' : Raw→K,t'∘Sum.inl=x ∧
      ∃ hp' : NativePivotGuard0203 (decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t')) g p SY SZ,
      let R' := normalizedPhysicalRow0203 (decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t')) g p SY SZ hp'
      R'.core i j=R.core i j ∧
      (∀u b,ordinary0134 (R'.donor u) (.inl b)=ordinary0134 (R.donor u) (.inl b)) ∧
      span K (Set.range (nativeFixedBasicMat0534 R' i j sBasic).col) ⊔
        span K (Set.range (fun l:s=>ordinary0134 (R'.donor l.val.1) (.inr l.val.2)))=⊤ := by
  classical
  intro x loc A Y hp P R fixed hS hOnto hNeed
  let Z := actualNormalizedQuot0203 SZ (nativeZUsed0203 A g p) hp.zTop
  obtain ⟨s,hs,z,Cmat,hDet,hFix,hKeep,hSp⟩ :=
    x2_actual_residual_deform0615 Y P fixed.col free hNeed hOnto
  let zNew (u:G) (l:F u) : J₀→K :=
    l.elim (fun b=>(A.donor u).z (.inl b))
      (fun q=>if h:(⟨u,q⟩ : Σu,Q u⊕T u)∈s then SZ.symm (0,z ⟨⟨u,q⟩,h⟩)
        else (A.donor u).z (.inr q))
  have hy (u:G) : (A.donor u).y=(Y u).col := rfl
  have hYbasic (u:G) (b:B u) : (Y u*Cmat u).col (.inl b)=(Y u).col (.inl b) := by
    have hb : (Cmat u).mulVec (Pi.single (.inl b) 1)=Pi.single (.inl b) 1 :=
      hFix u _ (fun q=>by simp)
    rw [Matrix.mulVec_single_one] at hb
    change (Y u).mulVec ((Cmat u).col (.inl b))=_
    rw [hb,Matrix.mulVec_single_one]
  have hGkeep (q:Q g⊕T g) : (⟨g,q⟩ : Σu,Q u⊕T u)∉s :=
    fun h=>hg _ (hs h) rfl
  have hPkeep (q:Q p⊕T p) : (⟨p,q⟩ : Σu,Q u⊕T u)∉s :=
    fun h=>hp₀ _ (hs h) rfl
  have hJkeep (q:Q j⊕T j) : (⟨j,q⟩ : Σu,Q u⊕T u)∉s :=
    fun h=>hj _ (hs h) rfl
  have hIkeep (q:T i) : (⟨i,Sum.inr q⟩ : Σu,Q u⊕T u)∉s :=
    fun h=>hi q (hs h)
  have hYG : Y g*Cmat g=Y g := by
    ext r l
    cases l with
    | inl b=> exact congrFun (hYbasic g b) r
    | inr q=>exact congrFun (hKeep g q (hGkeep q)) r
  have hZkeep (u:G) (h : ∀ q:Q u⊕T u,(⟨u,q⟩ : Σu,Q u⊕T u)∉s) :
      zNew u=(A.donor u).z := by
    funext l
    cases l with
    | inl b=>rfl
    | inr q=>exact dif_neg (h q)
  obtain ⟨t',ht',hp',hRead⟩ := x2_native_extra_install0615 star e Next Out Own t g p SY SZ Cmat zNew
    hS hDet hFix hYG (hZkeep g hGkeep) (hZkeep p hPkeep) hp
  let A' := decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t')
  let R' := normalizedPhysicalRow0203 A' g p SY SZ hp'
  change A' = { A with donor := fun u=>{ A.donor u with y := (Y u*Cmat u).col, z := zNew u } } at hRead
  have hY' (u:G) : (A'.donor u).y=(Y u*Cmat u).col := by
    rw [hRead]
  have hZ' (u:G) : (A'.donor u).z=zNew u := by
    rw [hRead]
  have hYG' : nativeYMarked0203 A' g=nativeYMarked0203 A g := by
    unfold nativeYMarked0203
    rw [hY',hYG,←hy]
  have hZG' : nativeZUsed0203 A' g p=nativeZUsed0203 A g p := by
    unfold nativeZUsed0203
    rw [hZ' g,hZ' p,hZkeep g hGkeep,hZkeep p hPkeep]
  have hP : actualNormalizedQuot0203 SY (nativeYMarked0203 A' g) hp'.yTop=P :=
    native_frame_congr0615 SY _ _ hYG' _ _
  have hZ : actualNormalizedQuot0203 SZ (nativeZUsed0203 A' g p) hp'.zTop=Z :=
    native_frame_congr0615 SZ _ _ hZG' _ _
  have hRY (u:G) (l:F u) : (R'.donor u).y l=P ((Y u*Cmat u).col l) := by
    change actualNormalizedQuot0203 SY (nativeYMarked0203 A' g) hp'.yTop ((A'.donor u).y l)=_
    rw [hP,hY']
  have hRZ (u:G) (l:F u) : (R'.donor u).z l=Z (zNew u l) := by
    change actualNormalizedQuot0203 SZ (nativeZUsed0203 A' g p) hp'.zTop ((A'.donor u).z l)=_
    rw [hZ,hZ']
  have hRY0 (u:G) (l:F u) : (R.donor u).y l=P ((Y u).col l) := rfl
  have hRZ0 (u:G) (l:F u) : (R.donor u).z l=Z ((A.donor u).z l) := rfl
  have hSlope (u:G) : (R'.donor u).slope=(R.donor u).slope := by
    change (A'.donor u).slope=(A.donor u).slope
    rw [hRead]
  have hSpeed (u:G) : (R'.donor u).speed=(R.donor u).speed := by
    change (A'.donor u).speed=(A.donor u).speed
    rw [hRead]
  have hYb (u:G) (b:B u) : (R'.donor u).y (.inl b)=(R.donor u).y (.inl b) := by
    rw [hRY,hRY0,hYbasic]
  have hZb (u:G) (b:B u) : (R'.donor u).z (.inl b)=(R.donor u).z (.inl b) := by
    rw [hRZ,hRZ0]
    rfl
  have hIy (q:T i) : (R'.donor i).y (.inr (.inr q))=(R.donor i).y (.inr (.inr q)) := by
    rw [hRY,hRY0,hKeep i _ (hIkeep q)]
  have hIz (q:T i) : (R'.donor i).z (.inr (.inr q))=(R.donor i).z (.inr (.inr q)) := by
    rw [hRZ,hRZ0]
    exact congrArg Z (dif_neg (hIkeep q))
  have hJy : (R'.donor j).y=(R.donor j).y := by
    funext l
    cases l with
    | inl b=>exact hYb j b
    | inr q=>rw [hRY,hRY0,hKeep j q (hJkeep q)]
  have hJz : (R'.donor j).z=(R.donor j).z := by
    funext l
    rw [hRZ,hRZ0,hZkeep j hJkeep]
  have hW : R'.w=R.w := by change A'.w=A.w;rw [hRead]
  have hWp : R'.wp=R.wp := by change A'.wp=A.wp;rw [hRead]
  have hWc : R'.wc=R.wc := by change A'.wc=A.wc;rw [hRead]
  have ha : R'.anchor=R.anchor := by change A'.anchor=A.anchor;rw [hRead]
  obtain ⟨hCore,hOrd⟩ := x2_literal_core_extra_preserve0615 R R' i j hSlope hSpeed hYb hZb hIy hIz hJy hJz hW hWp hWc ha
  have hFixed : nativeFixedBasicMat0534 R' i j sBasic=fixed := by
    ext r l
    cases l with
    | inl l=>exact congrFun (congrFun hCore l) r
    | inr l=>exact congrFun (hOrd l.val.1 l.val.2) r
  have hExt (l:s) : ordinary0134 (R'.donor l.val.1) (.inr l.val.2)=
      freeThirdColumn0134 (P ((Y l.val.1*Cmat l.val.1).col (.inr l.val.2))) (z l) := by
    funext r
    change (R'.donor l.val.1).y (.inr l.val.2) r.1*(R'.donor l.val.1).z (.inr l.val.2) r.2=_
    rw [hRY,hRZ]
    have h : Z (zNew l.val.1 (.inr l.val.2))=z l := by
      change Z (if h:l.val∈s then SZ.symm (0,z ⟨l.val,h⟩) else (A.donor l.val.1).z (.inr l.val.2))=_
      rw [dif_pos l.property]
      unfold Z actualNormalizedQuot0203
      rw [LinearMap.comp_apply,LinearEquiv.coe_coe,SZ.apply_symm_apply]
      simp
    rw [h]
    rfl
  refine ⟨s,hs,t',ht',hp',hCore,hOrd,?_⟩
  rw [hFixed,show (fun l:s=>ordinary0134 (R'.donor l.val.1) (.inr l.val.2)) = _ from funext hExt]
  exact hSp

#print axioms x2_native_residual_carry0615
end RectangularH3.X2
