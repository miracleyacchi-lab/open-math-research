import X2NativePhysicalRank2113
import X2NativeProfileMatrix0245
import X2CotypeMixedNativeOrigin2253
import X2NativePivotGuard0245
import Mathlib.Algebra.MvPolynomial.Monad
namespace RectangularH3.X2
open Matrix MvPolynomial RectangularH3.X1 Module
variable {K G I₀ J₀ I Iphys J Ω : Type*} [Field K]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G → Type*}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
variable [∀g,Fintype (W g)] [∀g,Fintype (V₁ g)] [∀g,Fintype (V₂ g)] [∀g,Fintype (V₃ g)]
variable [Fintype I₀] [Fintype J₀] [Fintype I] [Fintype J]
variable [∀u,Fintype (WP u)] [∀u,Fintype (WC u)]
local notation "F" => Site0203 B Q T
local notation "Slots" => (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g) (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σg,Slots g))

/-- Read the entire evaluated profile on the *same* real raw witness t.
In particular this does not invoke the earlier active-owner rebuilding
procedure, which would discard the non-basic auxiliary rank evidence.
The true receiver P has the original g-frame as its kernel. -/
theorem x2_mixed_same_raw_rank0411
    (star : ∀u,Option (Q u ⊕ T u)) (e : ∀u,F u ≃ W u ⊕ (WP u ⊕ OC u) ⊕ EC u)
    (Next : ∀u,Matrix I₀ (V₁ u) (MvPolynomial Ω K))
    (Out : ∀u,Matrix I₀ (V₂ u) (MvPolynomial Ω K))
    (Own : ∀u,Matrix I₀ (V₃ u) (MvPolynomial Ω K))
    (t : Raw→K) (g p i j : G) (s : Finset (rawBasic0134 (B:=B)))
    (SY : YTopSplit0203 K B Q T g I₀ I) (SZ : ZTopSplit0203 K B Q T g p J₀ J)
    (P : (I₀→K)→ₗ[K](Iphys→K)) (hP : Function.Surjective P) :
    let orig := x2CotypeMixedNativeOrigin2253 (WC:=WC) (J₀:=J₀) star e Next Out Own
    let R := decodeNative0203 (x2CotypeMixedNativeChart2253 star e
      (fun x u=>(Next u).map (eval x)) (fun x u=>(Out u).map (eval x))
      (fun x u=>(Own u).map (eval x)) t)
    P.ker=(nativeYMarked0203 R g).range →
    ∀ hPiv : NativePivotGuard0203 R g p SY SZ,
    let Z := actualNormalizedQuot0203 SZ (nativeZUsed0203 R g p) hPiv.zTop
    let D : X2RawReceiver0134 K G Iphys J B Q T W WP WC :=
      ⟨fun u=>(R.donor u).project P Z,R.w,R.wp,R.wc,R.anchor⟩
    (((nativeProfileMatrix0245 g p i j SY SZ s).map (bind₁ orig)).map (eval t)).rank =
      (augmentedFreeThird0134 (D.core i j) D.freeBasicY s).rank := by
  classical
  intro orig R hKer hPiv Z D
  let y : NativeCoord0203 G I₀ J₀ B Q T W WP WC→K := fun l=>eval t (orig l)
  have hData : decodeNative0203 y=R :=
    congrArg decodeNative0203 (x2_cotype_mixed_native_origin_read2253 star e Next Out Own t)
  have hp : NativePivotGuard0203 (decodeNative0203 y) g p SY SZ := hData.symm ▸ hPiv
  have he : (((nativeProfileMatrix0245 g p i j SY SZ s).map (bind₁ orig)).map (eval t)) =
      (nativeProfileMatrix0245 g p i j SY SZ s).map (eval y) := by
    ext r c
    exact eval₂Hom_bind₁ (RingHom.id K) t orig (nativeProfileMatrix0245 g p i j SY SZ s r c)
  rw [he,native_profile_rank_read0245 y g p i j SY SZ hp
    ((native_y_det_iff0245 y g SY).mpr hp.yTop)
    ((native_z_det_iff0245 y g p SZ).mpr hp.zTop) s]
  have hAg (a r : X2RawReceiver0134 K G I₀ J₀ B Q T W WP WC) (h : a = r)
      (ha : NativePivotGuard0203 a g p SY SZ) (hr : NativePivotGuard0203 r g p SY SZ) :
      normalizedFullFree0203 a g p i j SY SZ ha s =
        normalizedFullFree0203 r g p i j SY SZ hr s := by
    subst r
    rfl
  rw [hAg _ _ hData hp hPiv]
  exact x2_native_physical_rank2113 R g p i j SY SZ hPiv P hP hKer s
#print axioms x2_mixed_same_raw_rank0411
end RectangularH3.X2
