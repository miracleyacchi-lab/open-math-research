import X2ShortPhysicalH0SameRaw0450
import X2ShortH0FromThreeSlots0225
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

/-- Insert the three given actual cofactor slot tables into a single literal
raw point. Other owners use only the specified original scalar tables,
not fictitious independent configurations or assumed pivot witnesses.
This consumes the physical angle-frame and H₀ rank readback on these
exact three banks and installs the same original g/p third pivot. -/
theorem x2_short_H0_from_three_slots_same_raw0450
    (star : ∀u,Option (Q u ⊕ T u)) (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
    (Next : ∀u,Matrix I₀ (V₁ u) (MvPolynomial Ω K))
    (Out : ∀u,Matrix I₀ (V₂ u) (MvPolynomial Ω K))
    (Own : ∀u,Matrix I₀ (V₃ u) (MvPolynomial Ω K))
    (x : Ω→K) (g p i j : G) (hgp : g≠p)
    (hij : i≠j) (hig : i≠g) (hip : i≠p) (hjg : j≠g) (hjp : j≠p)
    (vi : Slots i→K) (vj : Slots j→K) (vg : Slots g→K)
    (s₀ : ∀u,F u→K) (a₀ : G→K)
    (hSi : ∀l,vi (.slope l)=s₀ i l) (hSj : ∀l,vj (.slope l)=s₀ j l)
    (hSg : ∀l,vg (.slope l)=s₀ g l)
    (hAi : vi .anchor=a₀ i) (hAj : vj .anchor=a₀ j) (hAg : vg .anchor=a₀ g)
    (hS : ∀u,Function.Injective (s₀ u))
    (hB : ∀u (l : B u),s₀ u (.inl l)≠a₀ u)
    (hT : ∀u (l : T u),s₀ u (.inr (.inr l))≠a₀ u)
    (SY : YTopSplit0203 K B Q T g I₀ I) (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J)
    (P : (I₀→K)→ₗ[K](Iphys→K)) (hP : Function.Surjective P)
    (Di : LiteralDonor0134 K (B i) (Q i ⊕ T i) Iphys J)
    (Dj : LiteralDonor0134 K (B j) (Q j ⊕ T j) Iphys J)
    (z : ∀u,F u→J→K) (hzi : z i=Di.z) (hzj : z j=Dj.z) :
    let Frame (u : G) (v : Slots u→K) := cotypeMixedOwnerFrame2253 v (star u) (e u)
      ((Next u).map (eval x)) ((Out u).map (eval x)) ((Own u).map (eval x))
    let Jg := (Frame g vg).mulVecLin
    let w (u : G) (v : Slots u→K) (l : W u) (b : B u) := v (.w b l)
    let wp (l : WP i) (b : B i) := ∑ j' : W i,vi (.w b j')*vi (.wp j' l)
    let wc (l : WC j) (b : B j) := ∑ j' : W j,vj (.w b j')*vj (.wc j' l)
    Function.Bijective (frameTop0203 SY Jg) → P.ker=Jg.range →
    (fun l=>vi (.slope l))=Di.slope → (fun l=>vi (.speed l))=Di.speed →
      P ∘ (fun l row=>Frame i vi row l)=Di.y →
    (fun l=>vj (.slope l))=Dj.slope → (fun l=>vj (.speed l))=Dj.speed →
      P ∘ (fun l row=>Frame j vj row l)=Dj.y →
    finrank K (span K (Set.range (literalCoreColumn0134 Di Dj (w i vi) wp (vj .anchor) (w j vj) wc))) =
      Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) →
    ∃ t : Raw→K,
      let A := decodeNative0203 (x2CotypeMixedNativeChart2253 star e
        (fun x u=>(Next u).map (eval x)) (fun x u=>(Out u).map (eval x))
        (fun x u=>(Own u).map (eval x)) t)
      t ∘ Sum.inl=x ∧
      P.ker=(nativeYMarked0203 A g).range ∧ P ∘ (A.donor j).y=Dj.y ∧
      NativePivotGuard0203 A g p SY (cotypeOriginalThirdSplit1702 (K:=K) g p eZ) ∧
      (((nativeProfileMatrix0245 g p i j SY (cotypeOriginalThirdSplit1702 (K:=K) g p eZ)
        (∅ : Finset (rawBasic0134 (B:=B)))).map
        (bind₁ (x2CotypeMixedNativeOrigin2253 star e Next Out Own))).map (eval t)).rank =
          Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) := by
  classical
  intro Frame Jg w wp wc hTop hKer hi₁ hi₂ hi₃ hj₁ hj₂ hj₃ hRank
  let fallback (u : G) : Slots u → K
    | .slope l => s₀ u l
    | .speed l => s₀ u l
    | .anchor => a₀ u
    | _ => 0
  let v (u : G) : Slots u→K :=
    if h : u=i then h.symm ▸ vi else
    if h : u=j then h.symm ▸ vj else
    if h : u=g then h.symm ▸ vg else fallback u
  have hiv : v i=vi := by simp [v]
  have hjv : v j=vj := by simp [v,hij.symm]
  have hgv : v g=vg := by simp [v,hig.symm,hjg.symm]
  have hsv (u : G) (l : F u) : v u (.slope l)=s₀ u l := by
    by_cases h : u=i
    · subst u; rw [hiv]; exact hSi l
    by_cases h' : u=j
    · subst u; rw [hjv]; exact hSj l
    by_cases h'' : u=g
    · subst u; rw [hgv]; exact hSg l
    simp only [v,dif_neg h,dif_neg h',dif_neg h'',fallback]
  have hav (u : G) : v u .anchor=a₀ u := by
    by_cases h : u=i
    · subst u; rw [hiv]; exact hAi
    by_cases h' : u=j
    · subst u; rw [hjv]; exact hAj
    by_cases h'' : u=g
    · subst u; rw [hgv]; exact hAg
    simp only [v,dif_neg h,dif_neg h',dif_neg h'',fallback]
  let t₀ : Raw→K := Sum.elim x (fun q=>v q.1 q.2)
  let R := decodeNative0203 (x2CotypeMixedNativeChart2253 star e
    (fun y u=>(Next u).map (eval y)) (fun y u=>(Out u).map (eval y))
    (fun y u=>(Own u).map (eval y)) t₀)
  have hRead (u : G) (l : F u) (row : I₀) : (R.donor u).y l row=Frame u (v u) row l := rfl
  have hYG : nativeYMarked0203 R g=Jg := by
    apply LinearMap.ext
    intro y
    funext row
    change (Fintype.linearCombination K (R.donor g).y) y row = (Frame g vg).mulVec y row
    simp only [Fintype.linearCombination_apply,Matrix.mulVec,dotProduct,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hRead,hgv,mul_comm]
  have hYi : P ∘ (R.donor i).y=Di.y := by
    change P ∘ (fun l row=>Frame i (v i) row l)=Di.y
    rw [hiv]; exact hi₃
  have hYj : P ∘ (R.donor j).y=Dj.y := by
    change P ∘ (fun l row=>Frame j (v j) row l)=Dj.y
    rw [hjv]; exact hj₃
  have hiSlope : (R.donor i).slope=Di.slope := by
    change (fun l=>v i (.slope l))=Di.slope
    rw [hiv]; exact hi₁
  have hiSpeed : (R.donor i).speed=Di.speed := by
    change (fun l=>v i (.speed l))=Di.speed
    rw [hiv]; exact hi₂
  have hjSlope : (R.donor j).slope=Dj.slope := by
    change (fun l=>v j (.slope l))=Dj.slope
    rw [hjv]; exact hj₁
  have hjSpeed : (R.donor j).speed=Dj.speed := by
    change (fun l=>v j (.speed l))=Dj.speed
    rw [hjv]; exact hj₂
  refine x2_short_physical_H0_same_raw0450 star e Next Out Own t₀ g p i j hgp
    hig hip hjg hjp SY eZ P hP Di Dj z hzi hzj (hYG.symm ▸ hTop)
    (hKer.trans (congrArg LinearMap.range hYG.symm))
    (fun u=>by
      change Function.Injective (fun l=>v u (.slope l))
      rw [funext (hsv u)]
      exact hS u)
    (fun u l=>by
      change v u (.slope (.inl l))≠v u .anchor
      rw [hsv,hav]
      exact hB u l)
    (fun u l=>by
      change v u (.slope (.inr (.inr l)))≠v u .anchor
      rw [hsv,hav]
      exact hT u l)
    hiSlope hiSpeed hYi hjSlope hjSpeed hYj ?_
  change finrank K (span K (Set.range (literalCoreColumn0134 Di Dj (w i (v i))
    (fun l b=>∑ j' : W i,v i (.w b j')*v i (.wp j' l)) (v j .anchor) (w j (v j))
    (fun l b=>∑ j' : W j,v j (.w b j')*v j (.wc j' l))))) = _
  rw [hiv,hjv]
  exact hRank

#print axioms x2_short_H0_from_three_slots_same_raw0450
end RectangularH3.X2
