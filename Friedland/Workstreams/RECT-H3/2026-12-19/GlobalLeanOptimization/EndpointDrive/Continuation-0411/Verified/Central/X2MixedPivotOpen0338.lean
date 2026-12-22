import X2CotypeMixedNativeOrigin2253
import X2NativePivotGuard0245
import Mathlib.Algebra.MvPolynomial.Monad
namespace RectangularH3.X2
open Matrix MvPolynomial RectangularH3.Contact
open scoped BigOperators

variable {K G I₀ J₀ I J Ω : Type*} [Field K] [Infinite K] [Fintype G] [Fintype I₀] [Fintype J₀]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G → Type*}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
variable [∀g,Fintype (W g)] [∀g,Fintype (V₁ g)] [∀g,Fintype (V₂ g)] [∀g,Fintype (V₃ g)]
local notation "F" => Site0203 B Q T
local notation "Slots" =>
  (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g)
    (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σ g, Slots g))

/-- The original top pivot and slope factors on the actual mixed raw
coordinates. Z and all slope/anchor factors are realized by literal slots
at one original point; only the genuine Y top minor needs an actual
separate witness. No abstract native affine open is used as a substitute
for a physical raw open. -/
theorem x2_mixed_pivot_open_from_y0338
    (star : ∀g,Option (Q g ⊕ T g))
    (e : ∀g,F g ≃ W g ⊕ (WP g ⊕ OC g) ⊕ EC g)
    (Next : ∀g, Matrix I₀ (V₁ g) (MvPolynomial Ω K))
    (Out : ∀g, Matrix I₀ (V₂ g) (MvPolynomial Ω K))
    (Own : ∀g, Matrix I₀ (V₃ g) (MvPolynomial Ω K))
    (g p : G) (hgp : g≠p) (SY : YTopSplit0203 K B Q T g I₀ I)
    (SZ : ZTopSplit0203 K B Q T g p J₀ J) :
    let NB := fun (x : Ω → K) u => (Next u).map (eval x)
    let OB := fun (x : Ω → K) u => (Out u).map (eval x)
    let MB := fun (x : Ω → K) u => (Own u).map (eval x)
    let Rec := fun t : Raw→K => decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
    (∃ t : Raw→K,Function.Bijective (frameTop0203 SY (nativeYMarked0203 (Rec t) g))) →
      Generic (fun t : Raw→K => NativePivotGuard0203 (Rec t) g p SY SZ) := by
  classical
  intro NB OB MB Rec hY
  let orig := x2CotypeMixedNativeOrigin2253 (J₀:=J₀) (WC:=WC) star e Next Out Own
  have hOr (t : Raw→K) : decodeNative0203 (fun l=>eval t (orig l))=Rec t := by
    unfold Rec
    rw [x2_cotype_mixed_native_origin_read2253]
  obtain ⟨q,hq⟩ := native_pivot_guard_witness0203 (W:=W) (WP:=WP) (WC:=WC) g p hgp SY SZ
  let z (u : G) : Slots u→K
    | .slope l => (q.donor u).slope l
    | .third l j => (q.donor u).z l j
    | .anchor => q.anchor u
    | _ => 0
  let t₀ : Raw→K := Sum.elim 0 (fun q=>z q.1 q.2)
  have hs (u : G) : ((Rec t₀).donor u).slope=(q.donor u).slope := rfl
  have hz (u : G) : ((Rec t₀).donor u).z=(q.donor u).z := rfl
  have ha (u : G) : (Rec t₀).anchor u=q.anchor u := rfl
  have hZ : Function.Bijective (frameTop0203 SZ (nativeZUsed0203 (Rec t₀) g p)) := by
    unfold nativeZUsed0203
    rw [hz g,hz p]
    exact hq.zTop
  have hS : NativeSlopeGuard0245 (Rec t₀) := by
    exact ⟨fun u=>by rw [hs]; exact hq.slopeDistinct u,
      fun u l=>by rw [hs,ha]; exact hq.anchorOffBasic u l,
      fun u l=>by rw [hs,ha]; exact hq.anchorOffStar u l⟩
  let dy := bind₁ orig (nativeYDen0245 g SY)
  let dz := bind₁ orig (nativeZDen0245 g p SZ)
  let ds := bind₁ orig nativeSepPoly0245
  have hEval (t : Raw→K) (f : NativeRing0245 K G I₀ J₀ B Q T W WP WC) :
      eval t (bind₁ orig f) = eval (fun l=>eval t (orig l)) f :=
    eval₂Hom_bind₁ (RingHom.id K) t orig f
  have hYe (t : Raw→K) : eval t dy≠0 ↔ Function.Bijective (frameTop0203 SY (nativeYMarked0203 (Rec t) g)) := by
    change eval t (bind₁ orig (nativeYDen0245 g SY)) ≠ 0 ↔ _
    rw [hEval,native_y_det_iff0245,hOr]
  have hZe (t : Raw→K) : eval t dz≠0 ↔ Function.Bijective (frameTop0203 SZ (nativeZUsed0203 (Rec t) g p)) := by
    change eval t (bind₁ orig (nativeZDen0245 g p SZ)) ≠ 0 ↔ _
    rw [hEval,native_z_det_iff0245,hOr]
  have hSe (t : Raw→K) : eval t ds≠0 ↔ NativeSlopeGuard0245 (Rec t) := by
    change eval t (bind₁ orig nativeSepPoly0245) ≠ 0 ↔ _
    rw [hEval,native_sep_eval_iff0245,hOr]
  obtain ⟨ty,hty⟩ := hY
  refine ⟨dy*dz*ds, mul_ne_zero (mul_ne_zero ?_ ?_) ?_,fun t ht=>?_⟩
  · intro h
    exact (hYe ty).mpr hty (by rw [h,map_zero])
  · intro h
    exact (hZe t₀).mpr hZ (by rw [h,map_zero])
  · intro h
    exact (hSe t₀).mpr hS (by rw [h,map_zero])
  · rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at ht
    obtain ⟨h₁,h₂,h₃⟩ := (hSe t).mp ht.2
    exact ⟨(hYe t).mp ht.1.1,(hZe t).mp ht.1.2,h₁,h₂,h₃⟩
#print axioms x2_mixed_pivot_open_from_y0338
end RectangularH3.X2
