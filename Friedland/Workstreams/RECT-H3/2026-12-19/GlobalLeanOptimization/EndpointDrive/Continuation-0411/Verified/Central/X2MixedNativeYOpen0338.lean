import X2CotypeMixedNativeOrigin2253
import X2CotypeRawOpen1352
import X2NativeKernelFrame0203

namespace RectangularH3.X2
open Matrix MvPolynomial RectangularH3.Contact

variable {K G I₀ J₀ I J Ω : Type*} [Field K] [Fintype G] [Fintype I₀]
variable {B Q T W WP OC EC WC V₁ V₂ V₃ : G → Type*}
variable [∀g,Fintype (B g)] [∀g,Fintype (Q g)] [∀g,Fintype (T g)]
variable [∀g,DecidableEq (B g)] [∀g,DecidableEq (Q g)] [∀g,DecidableEq (T g)]
variable [∀g,Fintype (W g)] [∀g,Fintype (V₁ g)] [∀g,Fintype (V₂ g)] [∀g,Fintype (V₃ g)]
local notation "F" => Site0203 B Q T
local notation "Slots" =>
  (fun g => CotypeOwnerSlot1444 (B g) (Q g ⊕ T g) J₀ (W g) (WP g) (OC g) (EC g)
    (WC g) (V₁ g) (V₂ g) (V₃ g))
local notation "Raw" => (Ω ⊕ (Σ g, Slots g))
local notation "R" => MvPolynomial Raw K

theorem x2_mixed_native_y_open0338
    (star : ∀g,Option (Q g ⊕ T g))
    (e : ∀g,F g ≃ W g ⊕ (WP g ⊕ OC g) ⊕ EC g)
    (Next : ∀g, Matrix I₀ (V₁ g) (MvPolynomial Ω K))
    (Out : ∀g, Matrix I₀ (V₂ g) (MvPolynomial Ω K))
    (Own : ∀g, Matrix I₀ (V₃ g) (MvPolynomial Ω K))
    :
    let NB := fun (x : Ω → K) u => (Next u).map (eval x)
    let OB := fun (x : Ω → K) u => (Out u).map (eval x)
    let MB := fun (x : Ω → K) u => (Own u).map (eval x)
    let Rseed := fun t => decodeNative0203 (x2CotypeMixedNativeChart2253 star e NB OB MB t)
    (∀u,∃ t : Raw → K,Function.Injective (nativeFullY0203 ((Rseed t).donor u))) →
    Generic (fun t => ∀u,Function.Injective (nativeFullY0203 ((Rseed t).donor u))) := by
  intro NB OB MB Rseed hY
  let origin := x2CotypeMixedNativeOrigin2253 (J₀:=J₀) (WC:=WC) star e Next Out Own
  have ho (t : Raw → K) : (fun l => eval t (origin l)) =
      x2CotypeMixedNativeChart2253 star e NB OB MB t :=
    x2_cotype_mixed_native_origin_read2253 star e Next Out Own t
  let ym (u : G) : Matrix I₀ (F u) R := Matrix.of (fun i j => origin (.y u j i))
  have hym (t : Raw → K) (u : G) : (ym u).map (eval t) =
      Matrix.of (fun i j => ((Rseed t).donor u).y j i) := by
    ext i j
    change eval t (origin (.y u j i)) = _
    exact congrFun (ho t) (.y u j i)
  have gY : Generic (fun t => ∀u,Function.Injective (nativeFullY0203 ((Rseed t).donor u))) := by
    apply generic_forall
    intro u
    have hn : ∃ t : Raw → K, Function.Injective ((ym u).map (eval t)).mulVec := by
      obtain ⟨t,ht⟩ := hY u
      refine ⟨t,?_⟩
      rw [hym]
      exact ht
    exact (cotype_injective_generic1352 (ym u) hn).mono (fun t ht => by
      rw [hym] at ht
      exact ht)
  exact gY

#print axioms x2_mixed_native_y_open0338
end RectangularH3.X2
