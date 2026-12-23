import X2ShortH0ThreeSlotsSameRaw0450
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

/-- Resource-bounded package of the actual three slot inputs of the
already accepted same-raw consumer. All fields are the exact promises of
that consumer, on one physical ambient coefficient point x. -/
structure CollisionThreeSlotWitness1225
    (star : ∀u,Option (Q u ⊕ T u)) (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
    (Next : ∀u,Matrix I₀ (V₁ u) (MvPolynomial Ω K))
    (Out : ∀u,Matrix I₀ (V₂ u) (MvPolynomial Ω K))
    (Own : ∀u,Matrix I₀ (V₃ u) (MvPolynomial Ω K))
    (g i j : G) (s₀ : ∀u,F u→K) (a₀ : G→K)
    (SY : YTopSplit0203 K B Q T g I₀ I)
    (P : (I₀→K)→ₗ[K](Iphys→K)) : Type _ where
  x : Ω→K
  vi : Slots i→K
  vj : Slots j→K
  vg : Slots g→K
  Di : LiteralDonor0134 K (B i) (Q i ⊕ T i) Iphys J
  Dj : LiteralDonor0134 K (B j) (Q j ⊕ T j) Iphys J
  z : ∀u,F u→J→K
  hzi : z i=Di.z
  hzj : z j=Dj.z
  hSi : ∀ l,vi (.slope l)=s₀ i l
  hSj : ∀ l,vj (.slope l)=s₀ j l
  hSg : ∀ l,vg (.slope l)=s₀ g l
  hAi : vi .anchor=a₀ i
  hAj : vj .anchor=a₀ j
  hAg : vg .anchor=a₀ g
  hTop : Function.Bijective (frameTop0203 SY
    (cotypeMixedOwnerFrame2253 vg (star g) (e g)
      ((Next g).map (eval x)) ((Out g).map (eval x)) ((Own g).map (eval x))).mulVecLin)
  hKer : P.ker=(cotypeMixedOwnerFrame2253 vg (star g) (e g)
      ((Next g).map (eval x)) ((Out g).map (eval x)) ((Own g).map (eval x))).mulVecLin.range
  hiSlope : (fun l=>vi (.slope l))=Di.slope
  hiSpeed : (fun l=>vi (.speed l))=Di.speed
  hiY : P ∘ (fun l row=>cotypeMixedOwnerFrame2253 vi (star i) (e i)
      ((Next i).map (eval x)) ((Out i).map (eval x)) ((Own i).map (eval x)) row l)=Di.y
  hjSlope : (fun l=>vj (.slope l))=Dj.slope
  hjSpeed : (fun l=>vj (.speed l))=Dj.speed
  hjY : P ∘ (fun l row=>cotypeMixedOwnerFrame2253 vj (star j) (e j)
      ((Next j).map (eval x)) ((Out j).map (eval x)) ((Own j).map (eval x)) row l)=Dj.y
  hRank : finrank K (span K (Set.range (literalCoreColumn0134 Di Dj
    (fun l b=>vi (.w b l)) (fun l b=>∑ t : W i,vi (.w b t)*vi (.wp t l))
    (vj .anchor) (fun l b=>vj (.w b l))
    (fun l b=>∑ t : W j,vj (.w b t)*vj (.wc t l))))) =
    Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j)

theorem x2_collision_h0_of_slots1225
    (star : ∀u,Option (Q u ⊕ T u)) (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
    (Next : ∀u,Matrix I₀ (V₁ u) (MvPolynomial Ω K))
    (Out : ∀u,Matrix I₀ (V₂ u) (MvPolynomial Ω K))
    (Own : ∀u,Matrix I₀ (V₃ u) (MvPolynomial Ω K))
    (g p i j : G) (hgp : g≠p) (hij : i≠j) (hig : i≠g) (hip : i≠p) (hjg : j≠g) (hjp : j≠p)
    (s₀ : ∀u,F u→K) (a₀ : G→K)
    (hS : ∀u,Function.Injective (s₀ u))
    (hB : ∀u (l : B u),s₀ u (.inl l)≠a₀ u)
    (hT : ∀u (l : T u),s₀ u (.inr (.inr l))≠a₀ u)
    (SY : YTopSplit0203 K B Q T g I₀ I) (eZ : J₀ ≃ (F g ⊕ F p) ⊕ J)
    (P : (I₀→K)→ₗ[K](Iphys→K)) (hP : Function.Surjective P)
    (d : CollisionThreeSlotWitness1225 (J:=J) (J₀:=J₀) (WC:=WC) star e Next Out Own g i j s₀ a₀ SY P) :
    ∃ t : Raw→K,
      let A := decodeNative0203 (x2CotypeMixedNativeChart2253 star e
        (fun x u=>(Next u).map (eval x)) (fun x u=>(Out u).map (eval x))
        (fun x u=>(Own u).map (eval x)) t)
      P.ker=(nativeYMarked0203 A g).range ∧ P ∘ (A.donor j).y=d.Dj.y ∧
      NativePivotGuard0203 A g p SY (cotypeOriginalThirdSplit1702 (K:=K) g p eZ) ∧
      (((nativeProfileMatrix0245 g p i j SY (cotypeOriginalThirdSplit1702 (K:=K) g p eZ)
        (∅ : Finset (rawBasic0134 (B:=B)))).map
        (bind₁ (x2CotypeMixedNativeOrigin2253 star e Next Out Own))).map (eval t)).rank =
          Fintype.card (coreMark0134 (B:=B) (Q:=Q) (T:=T) (W:=W) (WP:=WP) (WC:=WC) i j) := by
  exact Exists.imp (fun _ h=>h.2) (x2_short_H0_from_three_slots_same_raw0450 star e Next Out Own
    d.x g p i j hgp hij hig hip hjg hjp d.vi d.vj d.vg s₀ a₀ d.hSi d.hSj d.hSg
    d.hAi d.hAj d.hAg hS hB hT SY eZ P hP d.Di d.Dj d.z d.hzi d.hzj
    d.hTop d.hKer d.hiSlope d.hiSpeed d.hiY d.hjSlope d.hjSpeed d.hjY d.hRank)

#print axioms x2_collision_h0_of_slots1225
end RectangularH3.X2
