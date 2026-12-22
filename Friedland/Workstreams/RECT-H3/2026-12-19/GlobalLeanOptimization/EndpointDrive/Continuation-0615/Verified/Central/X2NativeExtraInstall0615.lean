import X2ActualInvertibleSource0615
import X2MixedNativeLocalWitness2253
namespace RectangularH3.X2
open Matrix Module LinearMap
open scoped BigOperators
variable {K G I₀ J₀ I J Ω : Type*} [Field K]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G→Type*}
variable [∀u,Fintype (B u)] [∀u,Fintype (Q u)] [∀u,Fintype (T u)]
  [∀u,DecidableEq (B u)] [∀u,DecidableEq (Q u)] [∀u,DecidableEq (T u)]
  [∀u,Fintype (W u)] [∀u,Fintype (V₁ u)] [∀u,Fintype (V₂ u)] [∀u,Fintype (V₃ u)]
local notation "F" => Site0203 B Q T
local notation "Slots" => (fun u=>CotypeOwnerSlot1444 (B u) (Q u⊕T u) J₀
  (W u) (WP u) (OC u) (EC u) (WC u) (V₁ u) (V₂ u) (V₃ u))
local notation "Raw" => (Ω⊕(Σu,Slots u))

/-- Install the complete selected residual extra family on one original
raw point, preserving ambient, both receiver pivots, and all coefficient
banks. The new y's are exactly the permitted cofactor frame changes.
Third slots are the actual independent raw variables, not extra y variables. -/
theorem x2_native_extra_install0615
    (star : ∀u,Option (Q u⊕T u)) (e : ∀u,F u≃W u⊕(WP u⊕OC u)⊕EC u)
    (Next : (Ω→K)→∀u,Matrix I₀ (V₁ u) K)
    (Out : (Ω→K)→∀u,Matrix I₀ (V₂ u) K)
    (Own : (Ω→K)→∀u,Matrix I₀ (V₃ u) K)
    (t : Raw→K) (g p : G) (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (C : ∀u,Matrix (F u) (F u) K)
    (zNew : ∀u,F u→J₀→K) :
    let x := t ∘ Sum.inl
    let loc (u:G) : Slots u→K := fun s=>t (.inr ⟨u,s⟩)
    let A := decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t)
    let Y := fun u=>cotypeMixedOwnerFrame2253 (loc u) (star u) (e u) (Next x u) (Out x u) (Own x u)
    let A' : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC :=
      { A with donor := fun u=>{ A.donor u with y := (Y u*C u).col, z := zNew u } }
    (∀u,(x2MixedOwnerSource0338 (loc u) (star u) (e u)).det≠0) →
    (∀u,(C u).det≠0) →
    (∀u v,(∀ q:Q u⊕T u,v (.inr q)=0)→(C u).mulVec v=v) →
    (Y g * C g = Y g) →
    zNew g=(A.donor g).z → zNew p=(A.donor p).z →
    NativePivotGuard0203 A g p SY SZ →
    ∃ t' : Raw→K, t'∘Sum.inl=x ∧
      ∃ _hp' : NativePivotGuard0203 (decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t')) g p SY SZ,
      decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t')=A' := by
  classical
  intro x loc A Y A' hS hC hFix hG hzG hzP hp
  have hy (u:G) : (A.donor u).y=(Y u).col := rfl
  have hYMarked : nativeYMarked0203 A' g=nativeYMarked0203 A g := by
    unfold nativeYMarked0203
    rw [show (A'.donor g).y=(Y g*C g).col from rfl,hG,←hy]
  have hZUsed : nativeZUsed0203 A' g p=nativeZUsed0203 A g p := by
    unfold nativeZUsed0203
    rw [show (A'.donor g).z=zNew g from rfl,show (A'.donor p).z=zNew p from rfl,hzG,hzP]
  have hpA : NativePivotGuard0203 A' g p SY SZ := by
    refine ⟨?_,?_,hp.slopeDistinct,hp.anchorOffBasic,hp.anchorOffStar⟩
    · rw [hYMarked];exact hp.yTop
    · rw [hZUsed];exact hp.zTop
  have hOwner (u:G) (_h : True) : ∃ v : Slots u→K,
      (∀ l j,cotypeMixedOwnerFrame2253 v (star u) (e u) (Next x u) (Out x u) (Own x u) j l = (A'.donor u).y l j) ∧
      (∀ l,v (.slope l)=(A'.donor u).slope l) ∧
      (∀ l,v (.speed l)=(A'.donor u).speed l) ∧
      (∀ l j,v (.third l j)=(A'.donor u).z l j) ∧
      (∀ l b,v (.w b l)=A'.w u l b) ∧
      (∀ l b,∑ k:W u,v (.w b k)*v (.wp k l)=A'.wp u l b) ∧
      (∀ l b,∑ k:W u,v (.w b k)*v (.wc k l)=A'.wc u l b) ∧
      v .anchor=A'.anchor u := by
    obtain ⟨v,hs,hv,hz,hw,hwp,hwc,ha,hd,hFrame⟩ :=
      x2_actual_invertible_source0615 (loc u) (star u) (e u) (Next x u) (Out x u) (Own x u)
        (C u) (hC u) (hFix u) (hS u)
    let v' : Slots u→K
      | .third l j=>zNew u l j
      | s=>v s
    refine ⟨v',?_,hs,hv,fun _ _=>rfl,(fun l b=>hw b l),?_,?_,ha⟩
    · intro l j
      change cotypeMixedOwnerFrame2253 v (star u) (e u) (Next x u) (Out x u) (Own x u) j l=(Y u*C u) j l
      rw [hFrame]
    · intro l b
      change ∑ k:W u,v (.w b k)*v (.wp k l)=∑ k:W u,loc u (.w b k)*loc u (.wp k l)
      simp only [hw,hwp]
    · intro l b
      change ∑ k:W u,v (.w b k)*v (.wc k l)=∑ k:W u,loc u (.w b k)*loc u (.wc k l)
      simp only [hw,hwc]
  obtain ⟨t',ht',_,hp',hr⟩ := x2_mixed_native_local_witness2253 star e Next Out Own x
    (fun _=>True) g p trivial SY SZ A' hpA hOwner
  let Rec := decodeNative0203 (x2CotypeMixedNativeChart2253 star e Next Out Own t')
  have hd : Rec.donor=A'.donor := funext (fun u=>(hr u trivial).1)
  have hw : Rec.w=A'.w := funext (fun u=>(hr u trivial).2.1)
  have hwp : Rec.wp=A'.wp := funext (fun u=>(hr u trivial).2.2.1)
  have hwc : Rec.wc=A'.wc := funext (fun u=>(hr u trivial).2.2.2.1)
  have ha : Rec.anchor=A'.anchor := funext (fun u=>(hr u trivial).2.2.2.2)
  have hEq : Rec=A' := by
    cases hA : Rec
    cases hB : A'
    simp only [hA,hB] at hd hw hwp hwc ha
    subst_vars
    rfl
  exact ⟨t',ht',hp',hEq⟩
#print axioms x2_native_extra_install0615
end RectangularH3.X2
